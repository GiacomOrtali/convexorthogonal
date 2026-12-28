import ConvexOrthogonal.SeriesParallel.RegularBoundary

/-! §4.2, le:24. The series junction appears once on each side.
The proof first applies to the bare incidence lists, then to every
accepted assignment on these lists. -/
namespace ConvexOrthogonal.Series
open Boundary
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {u w w' v : PoleSpec (Dart E)} {x : State u w} {y : State w' v} {s : State u v}

private theorem simple (c : Cut G H) {a b : List (Dart E)} (h : Split G H a b)
    (single : (∀ i ∈ a, i ∉ c.A.darts) ∨ (∀ i ∈ b, i ∉ c.B.darts)) :
    c.graph.SimpleFace (a ++ b) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Boundary.merge c.A c.B h single
  rcases List.mem_append.mp ht with ha | hb
  · exact h.first_only c.A.partition (c.A.split.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  · exact h.second_only c.B.partition (c.B.split.mem_iff.mpr (List.mem_cons_of_mem _ hb))

theorem Cut.regular (c : Cut G H) (edges : (G.edges ++ H.edges).Nodup)
    (ha : G.RegularBoundary c.A.left c.A.right) (hb : H.RegularBoundary c.B.left c.B.right) :
    c.graph.RegularBoundary (c.B.left.linked c.A.left) (c.A.right.linked c.B.right) := by
  obtain ⟨al,ar,ai⟩ := segments ha c.A.partition c.A.cut
  obtain ⟨bl,br,bi⟩ := segments hb c.B.partition c.B.cut
  constructor
  · intro l hl
    rcases List.mem_append.mp hl with ha | hb
    · simpa only [List.append_nil] using simple c ⟨edges,ai l ha,Segment.empty H⟩ (.inr (by simp))
    · exact simple c ⟨edges,Segment.empty G,bi l hb⟩ (.inl (by simp))
  · have no := no_left c.B hb c.B.cut c.right
    have hh := simple c ⟨edges,al,bl.subset (List.subset_cons_of_subset _ (fun _ hx => hx))⟩
      (.inr no)
    apply hh.subset
    rw [Side.linked_darts]
    intro i hi
    simp only [Side.linked,List.mem_cons,List.mem_append] at hi ⊢
    grind
  · have no := no_right c.A ha c.A.cut c.left
    have hh := simple c ⟨edges,ar.subset (List.subset_cons_of_subset _ (fun _ hx => hx)),br⟩
      (.inl no)
    apply hh.subset
    rw [Side.linked_darts]
    intro i hi
    simp only [Side.linked,List.mem_cons,List.mem_append] at hi ⊢
    grind

theorem regular_forward [DecidableEq E] (hx : p.HasState x) (hy : q.HasState y)
    (h : Accepted x y s) (edges : (G.edges ++ H.edges).Nodup)
    (ha : Parallel.RegularSides p x.portU x.portV)
    (hb : Parallel.RegularSides q y.portU y.portV)
    (cg : G.DartConnected) (ch : H.DartConnected)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) :
    ∃ l r, ∃ j : Gluing p q x.portV y.portU l r, ∃ z : PartialShape j.graph,
      z.HasState s ∧ j.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      z.shape = j.shape ∧ z.angle = j.angle ∧ z.left = q.left.linked p.left ∧
      z.right = p.right.linked q.right ∧ j.graph.FollowsRotation ∧ j.graph.DartConnected ∧
      Parallel.RegularSides z s.portU s.portV := by
  have du := ha.right_end _ List.mem_cons_self
  have dv := hb.left_end _ List.mem_cons_self
  obtain ⟨l,r,j,z,hs,cost,shape,angle,hl,hr,hf⟩ := forward hx hy h edges du dv
  have reg : j.graph.RegularBoundary z.left z.right := by
    rw [hl,hr,← j.graph_eq du dv]
    exact (j.toCut du dv).regular edges (ha.boundary hx.2.2.2.1 hx.2.2.2.2)
      (hb.boundary hy.2.2.2.1 hy.2.2.2.2)
  exact ⟨l,r,j,z,hs,cost,shape,angle,hl,hr,hf rg rh,j.connected du dv cg ch,
    reg.sides hs.2.2.2.1 hs.2.2.2.2⟩

end ConvexOrthogonal.Series
