import ConvexOrthogonal.SeriesParallel.ParallelAcceptance
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-! §4.3, le:25. The two identifications preserve connectivity of the
dart graph. This is separate from Euler and the facial successor rule.
Together these are the incidence conditions for a connected sphere map. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H K : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {a : PortRecord ua} {b : PortRecord va} {tu tv : Join.Turn}

theorem Kept.vertex {c : Child p a b} (h : Kept c K) {l} (hl : l ∈ G.vertices) :
    ∃ m ∈ K.vertices, l ⊆ m := by
  rcases List.mem_cons.mp (c.U.split.mem_iff.mp hl) with rfl | ho
  · obtain ⟨m,hm,hu⟩ := h.U
    refine ⟨m,hm,?_⟩
    rw [← c.U.block] at hu
    exact fun _ hx => hu.subset (List.perm_append_comm.mem_iff.mp hx)
  rcases List.mem_cons.mp (c.split.mem_iff.mp ho) with rfl | hv
  · obtain ⟨m,hm,hv⟩ := h.V
    refine ⟨m,hm,?_⟩
    rw [← c.V.block] at hv
    exact fun _ hx => hv.subset (List.perm_append_comm.mem_iff.mp hx)
  exact ⟨_,h.others hv,fun _ hx => hx⟩

theorem Kept.connected {c : Child p a b} (h : Kept c K) (sub : G.edges ⊆ K.edges)
    {i k} (path : Relation.EqvGen G.DartStep i k) : Relation.EqvGen K.DartStep i k := by
  induction path with
  | rel i k step =>
    apply Relation.EqvGen.rel
    rcases step with ⟨l,hl,hi,hk⟩ | ⟨he,hk⟩
    · obtain ⟨m,hm,le⟩ := h.vertex hl
      exact .inl ⟨m,hm,le hi,le hk⟩
    · exact .inr ⟨sub he,hk⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hk => exact .trans _ _ _ ih hk

namespace Gluing
variable (j : Gluing p q x y s tu tv)

theorem kept : Kept j.A j.graph ∧ Kept j.B j.graph := by
  have u : y.portU.block ++ x.portU.block ∈ j.graph.vertices := by rw [← j.atU.blocks]; simp [graph]
  have v : x.portV.block ++ y.portV.block ∈ j.graph.vertices := by rw [← j.atV.blocks]; simp [graph]
  exact ⟨⟨fun _ h => by simp [graph,h],⟨_,u,List.infix_append_right⟩,⟨_,v,List.infix_append_left⟩⟩,
    ⟨fun _ h => by simp [graph,h],⟨_,u,List.infix_append_left⟩,⟨_,v,List.infix_append_right⟩⟩⟩

theorem connected (hg : G.DartConnected) (hh : H.DartConnected) : j.graph.DartConnected := by
  have au := j.A.U.vertices.mem_iff.mp (List.mem_append_left _ j.A.U.mem)
  have bu := j.B.U.vertices.mem_iff.mp (List.mem_append_left _ j.B.U.mem)
  have link : Relation.EqvGen j.graph.DartStep q.right.start p.right.start := by
    apply Relation.EqvGen.rel
    refine .inl ⟨s.portU.block,List.mem_cons_self,?_,?_⟩ <;> rw [j.atU.blocks]
    · exact List.mem_append_left _ j.B.U.mem
    · exact List.mem_append_right _ j.A.U.mem
  have toU (i) (hi : i ∈ Plane.darts j.graph.edges) :
      Relation.EqvGen j.graph.DartStep i p.right.start := by
    rcases List.mem_append.mp ((Plane.mem_darts _ _).mp hi) with ha | hb
    · exact j.kept.1.connected (List.subset_append_left _ _)
        (hg i ((Plane.mem_darts _ _).mpr ha) _ au)
    · exact .trans _ _ _ (j.kept.2.connected (List.subset_append_right _ _)
        (hh i ((Plane.mem_darts _ _).mpr hb) _ bu)) link
  exact fun i hi k hk => .trans _ _ _ (toU i hi) (.symm _ _ (toU k hk))

end Gluing
end ConvexOrthogonal.Parallel
