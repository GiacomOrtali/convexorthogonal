import ConvexOrthogonal.GeneralBiconnected.DirectFlowSolver
import ConvexOrthogonal.GeneralBiconnected.DirectCountCosts

/-! §5.4 th:general-variable-embedding. Link the uniform per-query
bound to the actual requests issued by the component solver. -/
namespace ConvexOrthogonal.Flow.Network.Direct
open External SPQR.Mixed.Machine

theorem Executed.time {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    {N : Network V A} {u : A → ℤ} {b : V → ℤ} {S : Solver} {K : Rounder}
    {t : ℕ} {r : Option (A → ℤ)} (h : Executed N u b S K t r)
    (hs : VanDenBrand S) (hr : KangPayor K) {m : ℕ}
    (size : Fintype.card V + Fintype.card A ≤ m) :
    t ≤ componentTime S K m := by
  obtain ⟨ps,valid,total,work⟩ := h.cost
  exact component_time hs hr size ps valid total work

end ConvexOrthogonal.Flow.Network.Direct
