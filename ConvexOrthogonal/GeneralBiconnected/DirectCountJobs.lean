import ConvexOrthogonal.GeneralBiconnected.DirectCountCosts

/-! §5.4 th:general-variable-embedding. Sum the actual running times
of the solver invocations. Failed checks still pay their linear cost. -/
namespace ConvexOrthogonal.SPQR.Mixed.Machine
open Direction Finset

variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {K : N → Type} [∀ i, DecidableEq (K i)] {ds : List (Direction D.tree)}
    (I : Machine K D L) (B : Skeletons D ds) (s : Slots D.tree)
    (order : List (Direction D.tree)) (ns : List N) (T : ℕ → ℕ) (extra : ℕ)

theorem direct_sum (cost : N → ℕ)
    (le : ∀ i ∈ rigidNodes D ns, ∀ h,
      cost i ≤ (I.outgoing B i h).trials (I.incoming s order) * T (B.size i)) :
    (∑ i ∈ rigidNodes D ns, (cost i + I.directAt B s order i * (extra * B.size i))) ≤
      I.directFast B s order ns T extra := by
  apply sum_le_sum
  intro i hi
  have h := (mem_filter.mp hi).2
  rw [Nat.mul_add]
  exact Nat.add_le_add_right ((le i hi h).trans (Nat.mul_le_mul_right _
    (I.direct_trials B s order i h))) _

end ConvexOrthogonal.SPQR.Mixed.Machine
