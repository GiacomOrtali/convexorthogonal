import ConvexOrthogonal.PlaneGraphs.IndexCycle
import ConvexOrthogonal.PlaneGraphs.Size

/-!
§§3.2 and 6. Compile the two dart partitions into the actual
index used in the solver. All lookups in the result read arrays.
-/
namespace ConvexOrthogonal.Layout
open Indexing
variable {D : Type} (G : Layout D) {n : ℕ}

theorem rows_pos {T : Type} {rs : List T} {f : T → List D}
    (h : (rs.flatMap f).Perm G.vertices.flatten) (pos : 0 < G.corners) :
    0 < rs.length := by
  by_contra! h'
  have e := h.length_eq
  rw [List.eq_nil_of_length_eq_zero (by omega : rs.length = 0)] at e
  exact Nat.ne_of_gt pos e.symm

def indexTables (a : Address G.vertices.flatten n) (pos : 0 < G.corners)
    (nd : G.vertices.flatten.Nodup)
    (part : (G.faces.flatMap Prod.snd).Perm G.vertices.flatten) : G.Indices := by
  have vp : (G.vertices.flatMap id).Perm G.vertices.flatten := by simp
  have pv := G.rows_pos vp pos
  have pf := G.rows_pos part pos
  let names := freeze G.vertices.flatten
  let tags := a.table pos
  let key := a.translate tags
  let kinds := render G.faces Prod.fst
  let vc := render G.vertices (fun r => r.map key)
  let fc := render G.faces (fun r => r.2.map key)
  let owner := lookupRows vc pv
  let face := lookupRows fc pf
  let dirs := directions fc pos
  let ps := G.virtual.flatMap (fun p => [p.1,p.2])
  let paid := ps.map key
  have vr := rendered_rows G.vertices id nd vp key (a.index nd pos) pv
  have fr := rendered_rows G.faces Prod.snd nd part key (a.index nd pos) pf
  have ds := directions_spec fc pos (fun i => face[i]) fr.2.1 fr.2.2
  have named : (fun c : G.CornerIx => names[c]) = G.vertices.flatten.get :=
    funext (frozen _)
  have eq : G.vertices.flatten = G.real.flatten ++ ps := by
    rw [vertices,List.flatten_append]
    rfl
  have paid_eq : paid.map G.vertices.flatten.get = ps := by
    rw [show paid = ps.map key from rfl,List.map_map]
    exact List.map_congr_left (f := G.vertices.flatten.get ∘ key) (g := id)
      (fun x hx => a.name nd pos (by rw [eq]; exact List.mem_append_right _ hx)) |>.trans
        (List.map_id _)
  let next : Equiv.Perm G.CornerIx := ⟨fun i => dirs.1[i],fun i => dirs.2[i],ds.1,ds.2.1⟩
  refine ⟨fun c => names[c],?_,fun c => owner[c],fun c => face[c],fun q => kinds[q],
    fun v => vc[v],fun q => fc[q],next,paid,vr.2.1,fr.2.1,?_,vr.2.2,fr.2.2,
    ?_,?_,?_,ds.2.2.1,ds.2.2.2⟩
  · rw [named]
    exact nd.injective_get
  · apply List.Nodup.of_map G.vertices.flatten.get
    rw [paid_eq]
    rw [eq] at nd
    exact (List.nodup_append.mp nd).2.1
  · intro l
    rw [named]
    have hn (i : G.VertexIx) : vc[i].map G.vertices.flatten.get = G.vertices.get i := vr.1 i
    simp only [hn]
    exact List.mem_iff_get
  · intro l
    rw [named]
    have hn (i : G.FaceIx) : fc[i].map G.vertices.flatten.get = (G.faces.get i).2 := fr.1 i
    have hk (i : G.FaceIx) : kinds[i] = (G.faces.get i).1 := rendered _ _ _
    simp only [hn,hk,Prod.mk.eta]
    exact List.mem_iff_get
  · rw [named]
    exact paid_eq

end ConvexOrthogonal.Layout
