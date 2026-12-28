import ConvexOrthogonal.GeneralBiconnected.RTrials
import ConvexOrthogonal.GeneralBiconnected.RGlobal

/-! §5.5 le:all-R-outputs. Count both pole orders for every reference
edge in a skeleton. The bound includes both mirrors, all retained
queries, port tuples, exceptional sets and frozen requests. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Finset
variable {N E V J : Type} {D : Data N E V} {L : Ports D}
    {W : Plane (Direction D.tree)} [DecidableEq (Direction D.tree)]

structure Outputs (J : Type) (L : Ports D) (W : Plane (Direction D.tree)) where
  scripts : ∀ d ∈ W.edges, ∀ b : Bool, Scripts J L d (L (d,b)).1 (L (d,b)).2

namespace Outputs
variable [DecidableEq E] [DecidableEq J] (O : Outputs J L W)

def Located := ∀ d hd b, Scripts.Located (O.scripts d hd b) W

variable (sub : ∀ d : Direction D.tree, Inputs L d)

def count (d : Direction D.tree) : Nat :=
  if hd : d ∈ W.edges then
    Scripts.trials (O.scripts d hd false) (sub d) + Scripts.trials (O.scripts d hd true) (sub d)
  else 0

def trials := ∑ d ∈ W.edges.toFinset, O.count sub d

def multiplier := 2 * Scripts.factor

theorem estimate (p : W.Partitions) (loc : O.Located) :
    O.trials sub ≤ multiplier *
      (W.edges.length + 4*(∑ f ∈ W.faceSet, f.toFinset.card^4)) := by
  have work (d) (hd : d ∈ W.edges.toFinset) :
      O.count sub d ≤ multiplier * (1 + W.exceptions d) := by
    have mem := List.mem_toFinset.mp hd
    rw [count,dite_eq_left mem,multiplier,two_mul,add_mul]
    exact Nat.add_le_add (Scripts.trials_le _ (loc _ mem false) _)
      (Scripts.trials_le _ (loc _ mem true) _)
  refine (sum_le_sum work).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    List.toFinset_card_of_nodup p.unique,p.exceptions_sum]

theorem scaled (p : W.Partitions) (loc : O.Located) (k : Nat) :
    (k * W.edges.length) * O.trials sub ≤
      (k * multiplier * 4) *
        (W.edges.length^2 + W.edges.length*(∑ f ∈ W.faceSet, f.toFinset.card^4)) := by
  refine (Nat.mul_le_mul_left _ (O.estimate sub p loc)).trans ?_
  generalize W.edges.length = m
  generalize (∑ f ∈ W.faceSet, f.toFinset.card^4) = z
  calc
    _ ≤ k * m * (multiplier * (4*m + 4*z)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end Outputs
end ConvexOrthogonal.SPQR.Mixed
