module

public import ConvexOrthogonal.PlaneGraphs.Routing
public import Mathlib.Data.Fintype.BigOperators

/-!
# Existence and decoding of optimal augmented solutions (§§3.4 and 5.4)

The proof uses the repair lemma starting with zero capacities to
obtain existence of an integral optimum. This does not claim that
the algorithm of §3.4 uses that initialization or has its complexity.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A E : Type*}

def combine (N : Network V A) (H : Network V E) : Network V (A ⊕ E) :=
  ⟨Sum.elim N.src H.src, Sum.elim N.dst H.dst, Sum.elim N.cost H.cost⟩

variable [Fintype A] [Fintype E] {N : Network V A} {H : Network V E}

theorem value_combine (f : A → ℝ) (g : E → ℝ) :
    (N.combine H).value (Sum.elim f g) = N.value f + H.value g := by
  unfold value
  rw [Fintype.sum_sum_type]
  rfl

variable [DecidableEq V]

theorem div_combine {K : Type*} [AddCommGroup K] (f : A → K) (g : E → K) (x : V) :
    (N.combine H).div (Sum.elim f g) x = N.div f x + H.div g x := by
  unfold div
  rw [Fintype.sum_sum_type]
  rfl

variable {u : A → ℤ} {b : V → ℤ} {B : ℤ}

theorem augmented_iff {f : A → ℤ} {g : E → ℤ} :
    N.Augmented H u B b f g ↔
      (N.combine H).Feasible (Sum.elim u (fun _ => B)) b (Sum.elim f g) := by
  simp [Augmented, Feasible, Bounds, div_combine, Sum.forall, and_assoc]

theorem augmented_real_iff {f : A → ℝ} {g : E → ℝ} :
    N.AugmentedReal H u B b f g ↔
      (N.combine H).RealFeasible (Sum.elim u (fun _ => B)) b (Sum.elim f g) := by
  simp [AugmentedReal, RealFeasible, div_combine, Sum.forall, and_assoc]

theorem aug_optimal_of_combined {f : A → ℤ} {g : E → ℤ}
    (opt : (N.combine H).Optimal (Sum.elim u (fun _ => B)) b (Sum.elim f g)) :
    N.AugOptimal H u B b f g := by
  refine ⟨augmented_iff.mpr opt.1, ?_⟩
  intro r s hs
  have h := opt.2 _ (augmented_real_iff.mp hs)
  have eq : lift (Sum.elim f g) = Sum.elim (lift f) (lift g) := by
    funext a
    cases a <;> rfl
  rw [eq, value_combine, value_combine] at h
  exact h

variable [Fintype V]

/-- Every feasible network with integral capacities and supplies has
an integral optimum and a feasible residual potential. -/
theorem integral_optimum (feas : ∃ r, N.RealFeasible u b r) :
    ∃ f π, N.Optimal u b f ∧ N.Potential u f π := by
  classical
  have hf : N.Feasible (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, by simp [div]⟩
  have hp : N.Potential (fun _ => 0) (fun _ => 0) (fun _ => 0) := by simp [Potential]
  obtain ⟨r, η, _, _, opt, cert, _⟩ := local_flow_repair hf hp feas
  exact ⟨r, η, opt, cert⟩

/-- Existence of the augmented optimum, without assuming that any
original flow exists. -/
theorem augmented_optimum (N : Network V A) (conn : H.Connected)
    (hb : ∑ x, b x = 0) (hB : excess b ≤ B) (hu : ∀ a, 0 ≤ u a) :
    ∃ f g, N.AugOptimal H u B b f g := by
  obtain ⟨g, hg⟩ := augmented_feasible (N := N) conn hb hB hu
  obtain ⟨r, _, opt, _⟩ := integral_optimum ⟨_, (augmented_iff.mp hg).real⟩
  have eq : r = Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  rw [eq] at opt
  exact ⟨_, _, aug_optimal_of_combined opt⟩

/-- Single augmented optimization: every integral optimum either
decodes to an original optimum or certifies infeasibility. -/
theorem augmented_decision (N : Network V A) (conn : H.Connected)
    (hb : ∑ x, b x = 0) (hB : excess b ≤ B) (hu : ∀ a, 0 ≤ u a)
    (hc : ∀ a, 0 ≤ N.cost a) {U : A → ℤ} (upper : ∀ a, u a ≤ U a)
    (price : ∀ e, H.cost e = N.gamma U + 1) :
    (∃ f g, N.AugOptimal H u B b f g) ∧
      ∀ f g, N.AugOptimal H u B b f g →
        ((∀ e, g e = 0) ∧ N.Optimal u b f) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ r, N.RealFeasible u b r) := by
  have h0 : 0 ≤ B := le_trans (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) hB
  refine ⟨augmented_optimum N conn hb hB hu, ?_⟩
  intro f g h
  by_cases hg : ∀ e, g e = 0
  · exact .inl ⟨hg, h.restrict h0 hg⟩
  · exact .inr ⟨not_forall.mp hg, mt (h.avoids_iff h0 hc upper price).mpr hg⟩

end ConvexOrthogonal.Flow.Network
