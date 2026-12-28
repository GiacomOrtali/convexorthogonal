import ConvexOrthogonal.GeneralBiconnected.ClosedTables
import ConvexOrthogonal.SeriesParallel.TripleMinimum
import ConvexOrthogonal.GeneralBiconnected.ChainDominance

/-! §5.1 le:closed-transitions. The search over child orders can be
performed before the single dominance scan for the output entry. -/
namespace ConvexOrthogonal.Table
variable {D : Type} [DecidableEq D] {u v ua va ub vb uc vc : PoleSpec D}

theorem chain_closed (hu : u.inside.length = 1) (hv : v.inside.length = 1) (n : Nat) :
    Closed (u := u) (v := v) (Chain.entry 4 n) (Enumeration.relax (Chain.entry 3 n)) := by
  apply closed_iff.mpr
  intro s hs
  rw [Enumeration.relax_correct, Chain.dominance_restrict hu hv hs]

private theorem lift_order {A B : State u v → Cost} (h : Closed A (Enumeration.relax B))
    (s : State u v) (hs : s.ThreeCapState) (n : Nat) :
    (∃ t, t.DominatesState s ∧ Below (B t) n) ↔
      ∃ t, t.DominatesState s ∧ Below (A t) n := by
  have he := h s hs n
  rw [Enumeration.relax_correct, State.dominanceTable, dominance_below] at he
  exact he

variable {A A' : State ua va → Cost} {B B' : State ub vb → Cost} {C C' : State uc vc → Cost}

theorem both_closed (a : Closed A A') (b : Closed B B') :
    Closed (u := u) (v := v) (Parallel.bothOrders A B)
      (Enumeration.relax (Parallel.bothOrders A' B')) := by
  intro s hs n
  rw [Enumeration.relax_correct, State.dominanceTable, dominance_below]
  simp only [Parallel.bothOrders_below, and_or_left, exists_or]
  exact or_congr (lift_order (parallel_closed a b) s hs n)
    (lift_order (parallel_closed b a) s hs n)

theorem six_closed (a : Closed A A') (b : Closed B B') (c : Closed C C') :
    Closed (u := u) (v := v) (Triple.sixOrders A B C)
      (Enumeration.relax (Triple.sixOrders A' B' C')) := by
  intro s hs n
  rw [Enumeration.relax_correct, State.dominanceTable, dominance_below]
  simp only [Triple.sixOrders_below, and_or_left, exists_or]
  exact or_congr (lift_order (triple_closed a b c) s hs n)
    (or_congr (lift_order (triple_closed a c b) s hs n)
    (or_congr (lift_order (triple_closed b a c) s hs n)
    (or_congr (lift_order (triple_closed b c a) s hs n)
    (or_congr (lift_order (triple_closed c a b) s hs n)
      (lift_order (triple_closed c b a) s hs n)))))

end ConvexOrthogonal.Table
