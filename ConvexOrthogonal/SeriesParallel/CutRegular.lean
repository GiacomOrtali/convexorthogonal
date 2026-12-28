import ConvexOrthogonal.SeriesParallel.RegularBoundary

/-! §4.3, le:25 and le:26. Preservation of simple face boundaries
and of the two pole conditions at a cut. This argument also applies
to a plane whose table has no feasible entry. -/
namespace ConvexOrthogonal
open Boundary
variable {E : Type} {G H I : Plane E}
namespace Parallel

private theorem simple (c : Cut G H) {a b : List (Dart E)} (h : Split G H a b)
    (hu : (∀ i ∈ a, i ∉ c.A.U.darts) ∨ (∀ i ∈ b, i ∉ c.B.U.darts))
    (hv : (∀ i ∈ a, i ∉ c.A.V.darts) ∨ (∀ i ∈ b, i ∉ c.B.V.darts)) :
    c.graph.SimpleFace (a ++ b) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · have hh := Boundary.merge c.A.U c.B.U h hu
    exact fun _ hi _ hj => hh _ (List.perm_append_comm.mem_iff.mp hi)
      _ (List.perm_append_comm.mem_iff.mp hj)
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Boundary.merge c.A.V c.B.V h hv
  rcases List.mem_append.mp ht with ha | hb
  · exact h.first_only c.A.U.partition (c.A.U.split.mem_iff.mpr (List.mem_cons_of_mem _
      (c.A.split.mem_iff.mpr (List.mem_cons_of_mem _ ha))))
  · exact h.second_only c.B.U.partition (c.B.U.split.mem_iff.mpr (List.mem_cons_of_mem _
      (c.B.split.mem_iff.mpr (List.mem_cons_of_mem _ hb))))

theorem Cut.simple_faces (c : Cut G H) (edges : (G.edges ++ H.edges).Nodup)
    (ha : G.RegularBoundary c.A.left c.A.right) (hb : H.RegularBoundary c.B.left c.B.right) :
    ∀ l ∈ c.graph.outer :: c.graph.inner, c.graph.SimpleFace l := by
  have g : G.outer = c.A.right.darts ++ c.A.left.darts := by
    rw [c.A.U.cut,c.A.leftU,c.A.rightU]
  have k : H.outer = c.B.right.darts ++ c.B.left.darts := by
    rw [c.B.U.cut,c.B.leftU,c.B.rightU]
  obtain ⟨al,ar,ai⟩ := segments ha c.A.U.partition g
  obtain ⟨bl,br,bi⟩ := segments hb c.B.U.partition k
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · have hh := simple c ⟨edges,al.subset (List.subset_cons_of_subset _ (fun _ hx => hx)),
        br.subset (List.subset_cons_of_subset _ (fun _ hx => hx))⟩
      (.inl (no_left c.A.U ha g c.A.startU)) (.inr (no_right c.B.V hb k c.B.startV))
    exact hh.subset (fun _ hx => List.perm_append_comm.mem_iff.mp hx)
  rcases List.mem_cons.mp hl with rfl | hl
  · exact simple c ⟨edges,ar.subset (List.subset_cons_of_subset _ (fun _ hx => hx)),
        bl.subset (List.subset_cons_of_subset _ (fun _ hx => hx))⟩
      (.inr (no_left c.B.U hb k c.B.startU)) (.inl (no_right c.A.V ha g c.A.startV))
  rcases List.mem_append.mp hl with ha | hb
  · simpa only [List.append_nil] using simple c ⟨edges,ai l ha,Segment.empty H⟩
      (.inr (by simp)) (.inr (by simp))
  · exact simple c ⟨edges,Segment.empty G,bi l hb⟩ (.inl (by simp)) (.inl (by simp))

theorem Cut.regular (c : Cut G H) (edges : (G.edges ++ H.edges).Nodup)
    (ha : G.RegularBoundary c.A.left c.A.right) (hb : H.RegularBoundary c.B.left c.B.right) :
    c.graph.RegularBoundary c.A.left c.B.right := by
  have all := c.simple_faces edges ha hb
  have ho := all _ List.mem_cons_self
  refine ⟨fun _ h => all _ (List.mem_cons_of_mem _ h),ho.subset ?_,ho.subset ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ hi
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ hi

end Parallel
namespace Triple

theorem Cut.regular (c : Cut G H I) (ha : G.RegularBoundary c.X.left c.X.right)
    (hb : H.RegularBoundary c.Y.left c.Y.right) (hi : I.RegularBoundary c.Z.left c.Z.right) :
    c.graph.RegularBoundary c.X.left c.Z.right :=
  c.second.regular c.disjoint (c.first.regular (List.nodup_append.mp c.disjoint).1 ha hb) hi

theorem Cut.simple_faces (c : Cut G H I) (ha : G.RegularBoundary c.X.left c.X.right)
    (hb : H.RegularBoundary c.Y.left c.Y.right) (hi : I.RegularBoundary c.Z.left c.Z.right) :
    ∀ l ∈ c.graph.outer :: c.graph.inner, c.graph.SimpleFace l :=
  c.second.simple_faces c.disjoint (c.first.regular (List.nodup_append.mp c.disjoint).1 ha hb) hi

end Triple
end ConvexOrthogonal
