module

public import ConvexOrthogonal.PlaneGraphs.AugmentedOptimum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Cost-preserving rounding (§3.4)

For integral divergences, shift each arc by the floor of its flow.
The residual real flow is feasible with integral supplies and capacities
zero or one. Integrality yields rounding without a cost increase. This
existence proof does not give the running time of the cited algorithm.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network
variable {V A : Type} (N : Network V A)

def Rounded (r : A → ℝ) (g : A → ℤ) := ∀ a, ⌊r a⌋ ≤ g a ∧ g a ≤ ⌈r a⌉

theorem Rounded.fixed {r : A → ℝ} {g : A → ℤ} (h : Rounded r g)
    {a : A} {z : ℤ} (ha : r a = (z : ℝ)) : g a = z := by
  have := h a
  rw [ha,Int.floor_intCast,Int.ceil_intCast] at this
  exact le_antisymm this.2 this.1

theorem Rounded.bounded {r : A → ℝ} {g u : A → ℤ} (h : Rounded r g)
    (bound : ∀ a, 0 ≤ r a ∧ r a ≤ (u a : ℝ)) : Bounds u g := by
  intro a
  have lo : (0 : ℤ) ≤ ⌊r a⌋ := Int.floor_nonneg.mpr (bound a).1
  have hi : ⌈r a⌉ ≤ u a := Int.ceil_le.mpr (bound a).2
  exact ⟨le_trans lo (h a).1,le_trans (h a).2 hi⟩

variable [Fintype A]

theorem value_add (f g : A → ℝ) : N.value (f + g) = N.value f + N.value g := by
  simp [value,mul_add,Finset.sum_add_distrib]

variable [DecidableEq V]

theorem div_add {K : Type} [AddCommGroup K] (f g : A → K) (x : V) :
    N.div (f + g) x = N.div f x + N.div g x := by
  unfold div
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  split <;> split <;> simp [add_comm]

variable [Fintype V] {N}

/-- In particular, b = 0 gives the existence of the circulation rounding
used by the paper. Each already integral arc stays fixed. -/
theorem round_flow (r : A → ℝ) {b : V → ℤ} (bal : ∀ x, N.div r x = (b x : ℝ)) :
    ∃ g : A → ℤ, (∀ x, N.div g x = b x) ∧ Rounded r g ∧
      N.value (lift g) ≤ N.value r := by
  let l := fun a => ⌊r a⌋
  let u := fun a => ⌈r a⌉ - l a
  let c := fun x => b x - N.div l x
  have shift : N.RealFeasible u c (r - lift l) := by
    constructor
    · intro a
      simp only [Pi.sub_apply,lift,u,Int.cast_sub]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_le_sub_right (Int.le_ceil _) _⟩
    · intro x
      have e := N.div_add (r - lift l) (lift l) x
      rw [sub_add_cancel,bal,N.div_lift] at e
      simp only [c,Int.cast_sub]
      exact eq_sub_of_add_eq e.symm
  obtain ⟨f,_,opt,_⟩ := integral_optimum ⟨_,shift⟩
  refine ⟨f + l,fun x => ?_,fun a => ?_,?_⟩
  · rw [div_add,opt.1.2]
    exact sub_add_cancel _ _
  · have := opt.1.1 a
    simp only [Pi.add_apply,u,l] at *
    omega
  · have cmp := opt.2 _ shift
    have eq : lift (f + l) = lift f + lift l := by ext; simp [lift]
    rw [eq,value_add]
    exact (add_le_add_left cmp _).trans_eq (by rw [← value_add,sub_add_cancel])

end ConvexOrthogonal.Flow.Network
