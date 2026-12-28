import ConvexOrthogonal.PlaneGraphs.BuildIndex
import ConvexOrthogonal.PlaneGraphs.Size

/-! §3.2. The original dart partitions induce the two partitions of G*. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} {G : Plane E}

theorem Partitions.darts_nodup (part : G.Partitions) : (darts G.edges).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => by simp, part.unique.imp ?_⟩
  intro a b h
  apply List.disjoint_left.mpr
  intro d
  simp
  grind

variable [DecidableEq E]

private def virtualDarts (G : Plane E) (e : E) : List (SubDart E) :=
  (G.positions e).flatMap (fun i => [.inr (e,i,false), .inr (e,i,true)])

private theorem virtual_eq (G : Plane E) :
    G.subdivision.vertices.flatten =
      G.vertices.flatten.map Sum.inl ++ G.edges.flatMap G.virtualDarts := by
  rw [Layout.vertices,List.flatten_append]
  simp only [subdivision, ← List.map_flatten]
  congr 1
  generalize G.edges = es
  induction es with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.map_append, List.flatten_append, ih, List.flatMap_cons]
    congr 1
    rw [List.map_map]
    rfl

theorem Partitions.subvertex_nodup (part : G.Partitions) :
    G.subdivision.vertices.flatten.Nodup := by
  rw [virtual_eq, List.nodup_append]
  refine ⟨(part.vertices.nodup_iff.mpr part.darts_nodup).map Sum.inl_injective,
    List.nodup_flatMap.mpr ⟨?_, part.unique.imp ?_⟩, ?_⟩
  · intro e _
    have nd : (G.positions e).Nodup := List.nodup_range
    refine List.nodup_flatMap.mpr ⟨fun _ _ => by simp, nd.imp ?_⟩
    intro a b h
    apply List.disjoint_left.mpr
    intro x
    simp
    grind
  · intro a b h
    apply List.disjoint_left.mpr
    intro x
    simp [virtualDarts]
    grind
  · intro x hx a ha
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp ha
    simp [virtualDarts] at h
    grind

private theorem visit_nodup (G : Plane E) (d : Dart E) : (G.visit d).Nodup := by
  rw [visit, List.nodup_cons]
  refine ⟨by simp, ?_⟩
  apply List.Nodup.map
  · intro i j h
    simpa using h
  · split <;> simp [positions] <;> exact List.nodup_range

private def underlying : SubDart E → Dart E
  | .inl d => d
  | .inr (e,_,b) => (e,b)

private theorem underlying_visit {d : Dart E} {x : SubDart E} (h : x ∈ G.visit d) :
    underlying x = d := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl

private theorem walk_eq (G : Plane E) :
    G.subdivision.faces.flatMap Prod.snd = (G.outer :: G.inner).flatten.flatMap G.visit := by
  simp [Layout.faces, subdivision, List.flatMap_map, Function.comp_def]
  generalize G.inner = ls
  induction ls <;> simp_all

theorem Partitions.subwalk_perm (part : G.Partitions) :
    (G.subdivision.faces.flatMap Prod.snd).Perm G.subdivision.vertices.flatten := by
  rw [walk_eq]
  apply (part.walks.flatMap_right G.visit).trans
  have nd : ((darts G.edges).flatMap G.visit).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun d _ => visit_nodup G d, part.darts_nodup.imp ?_⟩
    intro a b h
    apply List.disjoint_left.mpr
    intro x hx hy
    exact h ((underlying_visit hx).symm.trans (underlying_visit hy))
  apply (List.perm_ext_iff_of_nodup nd part.subvertex_nodup).mpr
  intro d
  rw [virtual_eq]
  rcases d with d | ⟨e,i,b⟩
  · simp [List.mem_flatMap, visit, virtualDarts]
    exact part.vertices.mem_iff.symm.trans List.mem_flatten
  · cases b <;>
      simp [List.mem_flatMap, visit, virtualDarts, mem_darts, Prod.exists]

/-- Every fixed embedding satisfying the dart partitions produces the
finite vertex, corner and face indices of the actual flow network. -/
theorem Partitions.index (h : G.Partitions) : Nonempty G.subdivision.Indices :=
  G.subdivision.hasIndex h.subvertex_nodup h.subwalk_perm

theorem Partitions.supply (h : G.Partitions) (I : G.subdivision.Indices)
    (hne : G.outer ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∑ x, I.supply x = 0 := by
  apply I.total_supply
  · cases ho : G.outer with
    | nil => contradiction
    | cons d l => simp [subdivision, ho, visit]
  · have hc := corner_count h
    have hn : G.subdivision.vertices.length =
        G.vertices.length + G.subdivision.virtual.length := by simp [Layout.vertices, subdivision]
    have hf : G.subdivision.faces.length = G.inner.length + 1 := by simp [Layout.faces, subdivision]
    unfold Layout.corners at hc
    simp only [Layout.VertexIx, Layout.FaceIx, Layout.CornerIx, Fintype.card_fin]
    omega

end ConvexOrthogonal.Plane
