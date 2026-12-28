import ConvexOrthogonal.External.MinimumCost

/-!
# Exact solver and costed circulation rounder (§3.4)

The rounder receives the simple solver instance with one extra hub
and prescribed integral hub flows. This call does not require planarity.
-/
namespace ConvexOrthogonal
open Flow

namespace Flow.Network
variable {V A : Type} {N : Network V A}

theorem Simple.close (h : N.Simple) (b : V → ℤ) : (N.close b).Simple := by
  obtain ⟨loop,inj,ne⟩ := h
  refine ⟨?_,?_,?_⟩
  · rintro (a|v)
    · exact fun eq => loop a (Sum.inl.inj eq)
    · by_cases hv : 0 ≤ b v <;> simp [Network.close,combine,auxiliary,hv]
  · rintro (a|v) (c|w)
    · exact fun s t => congrArg Sum.inl (inj a c (Sum.inl.inj s) (Sum.inl.inj t))
    · by_cases hw : 0 ≤ b w <;> simp [Network.close,combine,leaf,auxiliary,hw]
    · by_cases hv : 0 ≤ b v <;> simp [Network.close,combine,leaf,auxiliary,hv]
    · by_cases hv : 0 ≤ b v <;> by_cases hw : 0 ≤ b w <;>
        simp [Network.close,combine,auxiliary,hv,hw]
  · rintro (a|v) (c|w)
    · exact fun s t => ne a c (Sum.inl.inj s) (Sum.inl.inj t)
    · by_cases hw : 0 ≤ b w <;> simp [Network.close,combine,leaf,auxiliary,hw]
    · by_cases hv : 0 ≤ b v <;> simp [Network.close,combine,leaf,auxiliary,hv]
    · by_cases hv : 0 ≤ b v <;> by_cases hw : 0 ≤ b w <;>
        simp [Network.close,combine,auxiliary,hv,hw] <;> grind

theorem recover_integral [Fintype A] [DecidableEq V] [DecidableEq A]
    {u : A → ℤ} {b : V → ℤ} {s : A ⊕ A → ℤ}
    (h : N.subdivide.Optimal (duplicate u) (zeroExtend A b) s) :
    N.Optimal u b (s ∘ Sum.inl) := by
  have eq := subdivide_equal (N := N) (f := s) (fun a => h.1.2 (.inr a))
  rw [eq,optimal_simple] at h
  exact h

end Flow.Network

namespace External.Request
variable (P : Request)

def closed : Request where
  V := P.V ⊕ Unit
  A := P.A ⊕ P.V
  net := P.net.close P.supply
  cap := Sum.elim P.cap (Network.load P.supply)
  supply := fun _ => 0

def extend (r : P.A → ℝ) : P.closed.A → ℝ :=
  Sum.elim r (lift (Network.load P.supply))

theorem closed_n : P.closed.n = P.n + 1 := by
  change Fintype.card (P.V ⊕ Unit) = Fintype.card P.V + 1
  rw [Fintype.card_sum,Fintype.card_unit]
theorem closed_m : P.closed.m = P.m + P.n := Fintype.card_sum

variable {P}

theorem Exact.circle {r} (h : P.Exact r) (simple : P.net.Simple) :
    P.closed.Circle (P.extend r) := by
  refine ⟨simple.close _,?_,h.1.circulation⟩
  rintro (a|v)
  · exact h.1.1 a
  · refine ⟨?_,le_rfl⟩
    change (0 : ℝ) ≤ ((|P.supply v| : ℤ) : ℝ)
    exact_mod_cast abs_nonneg (P.supply v)

theorem Exact.rounded {r} (h : P.Exact r) {g}
    (ok : P.closed.Rounded (P.extend r) g) :
    P.net.Optimal P.cap P.supply (g ∘ Sum.inl) := by
  obtain ⟨feas,_,cmp⟩ := Network.restrict_rounding h.1 ok.1 ok.2.1 ok.2.2
  exact ⟨feas,fun s hs => cmp.trans (h.2 s hs)⟩

variable (P) (S : Solver) (K : Rounder)

def solution : P.A → ℤ := K.output P.closed (P.extend (S.output P)) ∘ Sum.inl

def roundSteps : ℕ := K.steps P.closed (P.extend (S.output P))

theorem correct (hp : P.Input) (solver : P.Exact (S.output P)) (rounder : KangPayor K) :
    P.net.Optimal P.cap P.supply (P.solution S K) := by
  obtain ⟨_,_,spec⟩ := rounder
  exact solver.rounded (spec _ _ (solver.circle hp.2.2.2.1)).1

theorem round_bound (K : Rounder) (h : KangPayor K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Request) (S : Solver), P.Input → P.Exact (S.output P) →
      (P.roundSteps S K : ℝ) ≤ B * (P.m + P.n : ℝ) * Real.log (P.n + 2) := by
  obtain ⟨B,hB,spec⟩ := h
  refine ⟨B,hB,?_⟩
  intro P S hp ok
  have bound := (spec _ _ (ok.circle hp.2.2.2.1)).2
  rw [closed_n,closed_m,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num] at bound
  exact bound

end External.Request
end ConvexOrthogonal
