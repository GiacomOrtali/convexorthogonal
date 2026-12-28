import ConvexOrthogonal.SeriesParallel.SeriesRotation

/-! §4.2, le:24. Test a pair of states using only the two port records
at w, inherited endpoint records, types and summaries. Once the two
children are supplied, a successful test constructs the joined incidence
system together with a partial shape, and the cost is exactly additive. -/

namespace ConvexOrthogonal.Series
open Join

variable {D : Type} {u w w' v : PoleSpec D}

def Accepted (x : State u w) (y : State w' v) (s : State u v) : Prop :=
  ∃ l r, x.portV.Junction y.portU l r ∧ x.kind = y.kind ∧ x.kind = s.kind ∧
    x.portU = s.portU ∧ y.portV = s.portV ∧
    acceptPath x.kind.left (readPath x.kind.left y.L l x.L) = true ∧
    acceptPath x.kind.right (readPath x.kind.right x.R r y.R) = true ∧
    (readPath x.kind.left y.L l x.L).info = s.L ∧
    (readPath x.kind.right x.R r y.R).info = s.R

section
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {u w w' v : PoleSpec (Dart E)} {x : State u w} {y : State w' v} {s : State u v}

/-- The two tests from the state are equivalent to testing the concrete
concatenations. This includes empty paths and the cap count in mixed types. -/
theorem accepted_iff (hx : p.HasState x) (hy : q.HasState y) :
    Accepted x y s ↔
    ∃ l r, x.portV.Junction y.portU l r ∧ p.kind = q.kind ∧ p.kind = s.kind ∧
      x.portU = s.portU ∧ y.portV = s.portV ∧
      Admissible p.kind.left (path q.L l p.L) ∧ Admissible p.kind.right (path p.R r q.R) ∧
      summary (path q.L l p.L) = s.L ∧ summary (path p.R r q.R) = s.R := by
  unfold Accepted
  rw [← hx.1, ← hy.1, ← hx.2.1, ← hy.2.1, ← hx.2.2.1, ← hy.2.2.1]
  by_cases hk : p.kind = q.kind
  · have hl : Admissible p.kind.left q.L := by rw [hk]; exact q.left_ok
    have hr : Admissible p.kind.right q.R := by rw [hk]; exact q.right_ok
    have pl : Admissible p.kind.left p.L := p.left_ok
    have pr : Admissible p.kind.right p.R := p.right_ok
    simp only [accept_path_iff _ hl pl, accept_path_iff _ pr hr]
    simp only [path_exact _ hl pl, path_exact _ pr hr]
    rfl
  · simp [hk]

variable [DecidableEq E]

/-- Forward implication of le:24 in the Plane model. The geometric inputs
are disjoint edge sets and distinct poles in each child. Compatibility
and completeness of the two w blocks are checked by Accepted. -/
theorem forward (hx : p.HasState x) (hy : q.HasState y) (h : Accepted x y s)
    (edges : (G.edges ++ H.edges).Nodup) (du : p.right.start ∉ x.portV.block)
    (dv : q.left.start ∉ y.portU.block) :
    ∃ l r, ∃ j : Gluing p q x.portV y.portU l r, ∃ z : PartialShape j.graph,
      z.HasState s ∧ j.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      z.shape = j.shape ∧ z.angle = j.angle ∧ z.left = q.left.linked p.left ∧
      z.right = p.right.linked q.right ∧
      (G.FollowsRotation → H.FollowsRotation → j.graph.FollowsRotation) := by
  obtain ⟨l,r,hj,hk,hs,hu,hv,hl,hr,sl,sr⟩ := (accepted_iff hx hy).mp h
  obtain ⟨A⟩ := piece_exists hx.2.2.2.2 (.inl rfl)
  obtain ⟨B⟩ := piece_exists hy.2.2.2.1 (.inr rfl)
  let j : Gluing p q x.portV y.portU l r := ⟨A,B,hj,edges,hk⟩
  exact ⟨l,r,j,j.combined hl hr,j.state hx.2.2.2.1 hy.2.2.2.2 du dv hl hr hs hu hv sl sr,
    j.cost,rfl,rfl,rfl,rfl,j.follows⟩

end
end ConvexOrthogonal.Series

