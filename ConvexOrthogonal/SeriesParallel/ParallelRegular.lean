import ConvexOrthogonal.SeriesParallel.ParallelConnectivity
import ConvexOrthogonal.SeriesParallel.ParallelFaces

/-! §4.3, le:25. Stronger forward direction for regular child planes.
Specifically this tracks the local embedding conditions in addition
to admissibility and cost. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} [DecidableEq E] {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}

theorem regular_forward (hx : p.HasState x) (hy : q.HasState y) (h : Accepted x y s)
    (edges : (G.edges ++ H.edges).Nodup)
    (ha : RegularSides p x.portU x.portV) (hb : RegularSides q y.portU y.portV)
    (cg : G.DartConnected) (ch : H.DartConnected)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) :
    ∃ tu tv, ∃ j : Gluing p q x y s tu tv, ∃ z : PartialShape j.graph,
      z.HasState s ∧ j.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      z.shape = j.shape ∧ z.angle = j.angle ∧ z.left = p.left ∧ z.right = q.right ∧
      j.graph.FollowsRotation ∧ j.graph.DartConnected ∧ RegularSides z s.portU s.portV ∧
      ∀ l ∈ j.graph.outer :: j.graph.inner, j.graph.SimpleFace l := by
  obtain ⟨tu,tv,j,z,hs,hc,sh,ang,hl,hr,hf⟩ :=
    forward hx hy h edges (ha.left_end _ List.mem_cons_self) (hb.left_end _ List.mem_cons_self)
  exact ⟨tu,tv,j,z,hs,hc,sh,ang,hl,hr,hf rg rh,j.connected cg ch,
    j.regular ha hb hl hr,j.simple_faces ha hb⟩

end ConvexOrthogonal.Parallel
