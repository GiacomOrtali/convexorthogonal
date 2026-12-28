module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Flows, divergence and potentials (§2, `par:flow-notation`, `guide:potential`)

Arc identifiers are independent of endpoints, so parallel arcs remain
distinct. The topology and costs stay fixed during a repair. Capacities
and supplies are arguments. The optimality certificate below compares
an integral flow against **all real feasible flows**.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow

structure Network (V A : Type*) where
  src : A → V
  dst : A → V
  cost : A → ℝ

variable {V A : Type*}

def Bounds (u f : A → ℤ) := ∀ e, 0 ≤ f e ∧ f e ≤ u e

def lift (f : A → ℤ) : A → ℝ := fun e => (f e : ℝ)

namespace Network

variable (N : Network V A)

noncomputable def reduced (π : V → ℝ) (e : A) :=
  N.cost e + π (N.src e) - π (N.dst e)

/-- Forward and reverse residual arcs are present independently. -/
def Potential (u f : A → ℤ) (π : V → ℝ) : Prop :=
  ∀ e, (f e < u e → 0 ≤ N.reduced π e) ∧ (0 < f e → N.reduced π e ≤ 0)

variable [Fintype A]

noncomputable def value (g : A → ℝ) := ∑ e, N.cost e * g e

variable [DecidableEq V]

def div {K : Type*} [AddCommGroup K] (f : A → K) (x : V) : K :=
  ∑ e, ((if N.src e = x then f e else 0) - (if N.dst e = x then f e else 0))

def Feasible (u : A → ℤ) (b : V → ℤ) (f : A → ℤ) :=
  Bounds u f ∧ ∀ x, N.div f x = b x

def RealFeasible (u : A → ℤ) (b : V → ℤ) (g : A → ℝ) :=
  (∀ e, 0 ≤ g e ∧ g e ≤ (u e : ℝ)) ∧ ∀ x, N.div g x = (b x : ℝ)

def Optimal (u : A → ℤ) (b : V → ℤ) (f : A → ℤ) :=
  N.Feasible u b f ∧ ∀ g, N.RealFeasible u b g → N.value (lift f) ≤ N.value g

def deficit (b : V → ℤ) (f : A → ℤ) (x : V) := b x - N.div f x

@[simp] theorem div_lift (f : A → ℤ) (x : V) :
    N.div (lift f) x = ↑(N.div f x) := by
  simp [div, lift]

variable {N} {u f : A → ℤ} {b : V → ℤ} {π : V → ℝ}

theorem Feasible.real (h : N.Feasible u b f) : N.RealFeasible u b (lift f) := by
  constructor
  · intro e
    unfold lift
    exact_mod_cast h.1 e
  · intro x
    rw [div_lift, h.2]

variable [Fintype V]

theorem sum_div (N : Network V A) {K : Type*} [AddCommGroup K] (g : A → K) :
    ∑ x, N.div g x = 0 := by
  unfold div
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

theorem Feasible.sum_zero (h : N.Feasible u b f) : ∑ x, b x = 0 := by
  simp_rw [← h.2]
  exact N.sum_div f

/-- Cancellation of the two incidence contributions of each arc. -/
theorem weighted_div (N : Network V A) (g : A → ℝ) (π : V → ℝ) :
    ∑ x, π x * N.div g x =
      ∑ e, (π (N.src e) - π (N.dst e)) * g e := by
  simp only [div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_sub, mul_ite, Finset.sum_sub_distrib, sub_mul]

theorem RealFeasible.reduced_value {g : A → ℝ} (h : N.RealFeasible u b g) (π : V → ℝ) :
    ∑ e, N.reduced π e * g e = N.value g + ∑ x, π x * (b x : ℝ) := by
  simp_rw [← h.2]
  rw [weighted_div, value, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold reduced
  ring

/-- A feasible potential is a dual certificate. No shortest-path or
minimum-cost-flow result is required for this implication. -/
theorem optimal_of_potential (hf : N.Feasible u b f) (hp : N.Potential u f π) :
    N.Optimal u b f := by
  refine ⟨hf, ?_⟩
  intro g hg
  have compare : ∑ e, N.reduced π e * lift f e ≤ ∑ e, N.reduced π e * g e := by
    apply Finset.sum_le_sum
    intro e _
    rcases lt_trichotomy (lift f e) (g e) with h | h | h
    · have hlt : f e < u e := by
        have := lt_of_lt_of_le h (hg.1 e).2
        unfold lift at this
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left h.le ((hp e).1 hlt)
    · exact le_of_eq (congrArg _ h)
    · have hpos : 0 < f e := by
        have := lt_of_le_of_lt (hg.1 e).1 h
        unfold lift at this
        exact_mod_cast this
      exact mul_le_mul_of_nonpos_left h.le ((hp e).2 hpos)
  rw [hf.real.reduced_value, hg.reduced_value] at compare
  exact le_of_add_le_add_right compare

end Network
end ConvexOrthogonal.Flow
