import ConvexOrthogonal.PlaneGraphs.Balance
import ConvexOrthogonal.Preliminaries.Indexing

/-! §3.2. Construct the finite indices from a pair of dart partitions. -/

namespace ConvexOrthogonal.Layout

variable {D : Type} (G : Layout D)
abbrev VertexIx := Fin G.vertices.length
abbrev CornerIx := Fin G.vertices.flatten.length
abbrev FaceIx := Fin G.faces.length
abbrev Indices := G.Index G.VertexIx G.CornerIx G.FaceIx

theorem hasIndex (nd : G.vertices.flatten.Nodup)
    (part : (G.faces.flatMap Prod.snd).Perm G.vertices.flatten) :
    Nonempty G.Indices := by
  have vx : (G.vertices.flatMap id).Perm G.vertices.flatten := by simp
  obtain ⟨corners,owner,vname,vnd,vmem⟩ := Indexing.rows G.vertices id nd vx
  obtain ⟨boundary,face,fname,fnd,fmem⟩ := Indexing.rows G.faces Prod.snd nd part
  obtain ⟨next,same,order⟩ := Indexing.cycle boundary face fnd fmem
  let ps := G.virtual.flatMap (fun p => [p.1,p.2])
  have eq : G.vertices.flatten = G.real.flatten ++ ps := by
    rw [vertices, List.flatten_append]
    rfl
  obtain ⟨paid,paid_eq⟩ := Indexing.positions (ds := G.vertices.flatten) ps
    (fun d hd => by rw [eq]; exact List.mem_append_right _ hd)
  refine ⟨⟨G.vertices.flatten.get,nd.injective_get,owner,face,
    fun i => (G.faces.get i).1, corners,boundary,next,paid,vnd,fnd,?_,vmem,fmem,
    ?_,?_,paid_eq,same,order⟩⟩
  · apply List.Nodup.of_map G.vertices.flatten.get
    rw [paid_eq]
    rw [eq] at nd
    exact (List.nodup_append.mp nd).2.1
  · intro l
    simp only [vname, id_eq]
    exact List.mem_iff_get
  · intro l
    simp only [fname, Prod.mk.eta]
    exact List.mem_iff_get

end ConvexOrthogonal.Layout
