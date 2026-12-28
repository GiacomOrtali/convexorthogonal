import ConvexOrthogonal.SeriesParallel.ParallelRotation

/-! §4.3, le:25. Complete forward construction for a fixed order of the
two children. Interchanging them realizes the other order. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} [DecidableEq E] {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}

theorem forward (hx : p.HasState x) (hy : q.HasState y) (h : Accepted x y s)
    (edges : (G.edges ++ H.edges).Nodup) (du : p.left.start ∉ x.portU.block)
    (dv : q.left.start ∉ y.portU.block) :
    ∃ tu tv, ∃ j : Gluing p q x y s tu tv, ∃ z : PartialShape j.graph,
      z.HasState s ∧ j.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      z.shape = j.shape ∧ z.angle = j.angle ∧ z.left = p.left ∧ z.right = q.right ∧
      (G.FollowsRotation → H.FollowsRotation → j.graph.FollowsRotation) := by
  obtain ⟨tu,tv,hu,hv,hl,_,_,hr,sl,sr,hf⟩ := (accepted_iff hx hy).mp h
  obtain ⟨A⟩ := child_exists hx.2.2.2.1 hx.2.2.2.2 du
  obtain ⟨B⟩ := child_exists hy.2.2.2.1 hy.2.2.2.2 dv
  let j : Gluing p q x y s tu tv := ⟨A,B,hu,hv,edges⟩
  exact ⟨tu,tv,j,j.combined hl hr hf,j.state hl hr hf sl sr,j.cost,rfl,rfl,rfl,rfl,j.follows⟩

end ConvexOrthogonal.Parallel
