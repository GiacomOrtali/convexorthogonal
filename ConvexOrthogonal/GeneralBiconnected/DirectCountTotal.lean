import ConvexOrthogonal.GeneralBiconnected.DirectCount
import ConvexOrthogonal.GeneralBiconnected.StreamingCache

/-! §5.4 th:general-variable-embedding. Bounds over the entries of
the actual cache used in the two sweeps. The work bound reserves
one full independent solve for every attempted branch. -/
namespace ConvexOrthogonal.SPQR.Mixed.Machine
open Direction MessageBounds Finset

variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {K : N → Type} [∀ i, DecidableEq (K i)] {ds : List (Direction D.tree)}
    (I : Machine K D L) (B : Skeletons D ds) (s : Slots D.tree)
    (order : List (Direction D.tree))

def directAt (i : N) :=
  if h : D.kind i = .R then
    (I.outgoing B i h).directAttempts (I.incoming s order)
  else 0

def directAttempts (ns : List N) :=
  ∑ i ∈ rigidNodes D ns, I.directAt B s order i

theorem direct_trials (i : N) (h : D.kind i = .R) :
    (I.outgoing B i h).trials (I.incoming s order) ≤ I.directAt B s order i := by
  rw [directAt,dite_eq_left h]
  exact Outputs.trials_le_direct _ _

variable (ns : List N) {n : ℕ}
    (loc : ∀ i h, (I.outgoing B i h).Located)
    (lin : (∑ i ∈ rigidNodes D ns, B.size i) ≤ 8*n)

include loc in
theorem direct_node (i : N) (h : D.kind i = .R) :
    I.directAt B s order i ≤ Outputs.directFactor * B.size i^4 := by
  rw [directAt,dite_eq_left h]
  exact (I.outgoing B i h).direct_le _ (B.part i h) (loc i h)

include loc lin in
theorem direct_bounds :
    I.directAttempts B s order ns ≤ Outputs.directFactor * (8*n)^4 := by
  refine le_trans ?_ (Nat.mul_le_mul_left _
    ((powers_le (rigidNodes D ns) B.size 3).trans (Nat.pow_le_pow_left lin 4)))
  rw [directAttempts,mul_sum]
  exact sum_le_sum (fun i hi => I.direct_node B s order loc i (mem_filter.mp hi).2)

end ConvexOrthogonal.SPQR.Mixed.Machine
