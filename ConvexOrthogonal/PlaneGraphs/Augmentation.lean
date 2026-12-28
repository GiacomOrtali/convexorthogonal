module

public import ConvexOrthogonal.Preliminaries.Flow

/-!
# Artificial arcs (§3.4, `th:1`, and §5.4)

The original and artificial arc sets share vertices. They remain
separate so that restriction and extension by zero are literal
projections. Any topology of artificial arcs works for the penalty test.
Existence of a feasible augmented flow is a separate routing question.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A E : Type*} [Fintype A] [Fintype E]
variable (N : Network V A) (H : Network V E)

/-- In §3.4, use the actual capacities. In §5.4, use the common upper
bounds for all of the configurations. -/
noncomputable def gamma (U : A → ℤ) := N.value (lift U)

theorem value_bound {u U : A → ℤ} {g : A → ℝ} (hc : ∀ a, 0 ≤ N.cost a)
    (hu : ∀ a, u a ≤ U a) (hg : ∀ a, g a ≤ (u a : ℝ)) :
    N.value g ≤ N.gamma U := by
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hc a)
  exact le_trans (hg a) (by unfold lift; exact_mod_cast hu a)

variable [DecidableEq V]

/-- Feasibility on the disjoint union of the two arc families. -/
def Augmented (u : A → ℤ) (B : ℤ) (b : V → ℤ) (f : A → ℤ) (g : E → ℤ) :=
  Bounds u f ∧ Bounds (fun _ => B) g ∧ ∀ x, N.div f x + H.div g x = b x

def AugmentedReal (u : A → ℤ) (B : ℤ) (b : V → ℤ) (f : A → ℝ) (g : E → ℝ) :=
  (∀ a, 0 ≤ f a ∧ f a ≤ (u a : ℝ)) ∧ (∀ e, 0 ≤ g e ∧ g e ≤ (B : ℝ)) ∧
  ∀ x, N.div f x + H.div g x = (b x : ℝ)

/-- An integral optimum after rounding, with optimality measured
against all real feasible solutions of the augmented problem. -/
def AugOptimal (u : A → ℤ) (B : ℤ) (b : V → ℤ) (f : A → ℤ) (g : E → ℤ) :=
  N.Augmented H u B b f g ∧ ∀ f' g', N.AugmentedReal H u B b f' g' →
    N.value (lift f) + H.value (lift g) ≤ N.value f' + H.value g'

variable {N H} {u U f : A → ℤ} {g : E → ℤ} {b : V → ℤ} {B : ℤ}

theorem AugOptimal.compare_original (h : N.AugOptimal H u B b f g) (hB : 0 ≤ B)
    {r : A → ℝ} (hr : N.RealFeasible u b r) :
    N.value (lift f) + H.value (lift g) ≤ N.value r := by
  have ext : N.AugmentedReal H u B b r (fun _ => 0) := by
    refine ⟨hr.1, fun _ => ⟨le_rfl, show (0 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB⟩, ?_⟩
    intro x
    rw [hr.2]
    simp [div]
  simpa [value] using h.2 _ _ ext

/-- The critical gap in the penalty argument comes from the
**integrality** of the artificial flows. -/
theorem penalty_lower (hc : ∀ a, 0 ≤ N.cost a) (hU : ∀ a, 0 ≤ U a)
    (price : ∀ e, H.cost e = N.gamma U + 1)
    (h : N.Augmented H u B b f g) (used : ∃ e, g e ≠ 0) :
    N.gamma U + 1 ≤ N.value (lift f) + H.value (lift g) := by
  have nonneg (w : A → ℤ) (hw : ∀ a, 0 ≤ w a) : 0 ≤ N.value (lift w) := by
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (hc a) (by unfold lift; exact_mod_cast hw a)
  have hΓ : 0 ≤ N.gamma U := nonneg U hU
  have hcost (e) : 0 ≤ H.cost e := by rw [price]; linarith
  have h0 := nonneg f (fun a => (h.1 a).1)
  obtain ⟨e, he⟩ := used
  have h1 : (1 : ℝ) ≤ lift g e := by
    have hn := (h.2.1 e).1
    have hu : 1 ≤ g e := by omega
    unfold lift
    exact_mod_cast hu
  have low : H.cost e * lift g e ≤ H.value (lift g) := by
    apply Finset.single_le_sum (f := fun j => H.cost j * lift g j) _ (Finset.mem_univ e)
    intro j _
    exact mul_nonneg (hcost j) (by unfold lift; exact_mod_cast (h.2.1 j).1)
  have := mul_le_mul_of_nonneg_left h1 (hcost e)
  rw [mul_one] at this
  have hx := le_trans this low
  rw [price] at hx
  linarith

/-- Feasibility test of `th:1`. Returning “infeasible” is valid even
against fractional solutions, once an integral augmented optimum is given. -/
theorem AugOptimal.avoids_iff (h : N.AugOptimal H u B b f g) (hB : 0 ≤ B)
    (hc : ∀ a, 0 ≤ N.cost a) (hu : ∀ a, u a ≤ U a)
    (price : ∀ e, H.cost e = N.gamma U + 1) :
    (∀ e, g e = 0) ↔ ∃ r, N.RealFeasible u b r := by
  constructor
  · intro hg
    have hf : N.Feasible u b f := by
      refine ⟨h.1.1, fun x => ?_⟩
      simpa [div, hg] using h.1.2.2 x
    exact ⟨_, hf.real⟩
  · rintro ⟨r, hr⟩ e
    by_contra he
    have hU (a) : 0 ≤ U a := le_trans (le_trans (h.1.1 a).1 (h.1.1 a).2) (hu a)
    have lower := penalty_lower hc hU price h.1 ⟨e, he⟩
    have upper := N.value_bound hc hu (fun a => (hr.1 a).2)
    have cmp := h.compare_original hB hr
    linarith

/-- Optimality of the restriction is independent of the penalty size. -/
theorem AugOptimal.restrict (h : N.AugOptimal H u B b f g) (hB : 0 ≤ B)
    (hg : ∀ e, g e = 0) : N.Optimal u b f := by
  refine ⟨⟨h.1.1, fun x => ?_⟩, ?_⟩
  · simpa [div, hg] using h.1.2.2 x
  · intro r hr
    simpa [value, lift, hg] using h.compare_original hB hr

end ConvexOrthogonal.Flow.Network
