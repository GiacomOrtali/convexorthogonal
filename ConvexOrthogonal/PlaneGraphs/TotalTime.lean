import ConvexOrthogonal.PlaneGraphs.Runtime

/-!
# Time accounting for a single call (§§3.4 and 6)

The three terms charge the solver, circulation rounding and w local
operations separately. The expected bound only uses almost-sure
correctness of the solver. No independence of times is needed.
-/
namespace ConvexOrthogonal.External.Request
open MeasureTheory

def total (P : Request) (S : Solver) (K : Rounder) (w : ℕ) : ℝ :=
  (S.steps P : ℝ) + (P.roundSteps S K : ℝ) + (w : ℝ)

theorem deterministic_total (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (A : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Request) (n w : ℕ), P.Input → P.Size n → w ≤ A*n →
      P.total S K w ≤ C * (n : ℝ)^(1+ε) := by
  obtain ⟨B,hB,round⟩ := round_scaled K hk
  obtain ⟨D,hD,solve⟩ := deterministic_scaled S hs ε he
  let L := Real.log 2 + ε⁻¹
  have hl : 0 ≤ L := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  refine ⟨D + B*L + A,by positivity,?_⟩
  intro P n w hp sz hw
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast sz.positive
  have fac : (n : ℝ)^(1+ε) = n * (n : ℝ)^ε := by
    rw [Real.rpow_add (by linarith : 0 < (n : ℝ)),Real.rpow_one]
  have wl : (w : ℝ) ≤ A * (n : ℝ)^(1+ε) := by
    rw [fac]
    have wa : (w : ℝ) ≤ A * (n : ℝ) := by exact_mod_cast hw
    exact wa.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn he.le)) (by positivity))
  have rl : (P.roundSteps S K : ℝ) ≤ (B*L) * (n : ℝ)^(1+ε) := by
    refine (round P S n hp sz (hs.1 _ hp)).trans ?_
    rw [fac]
    exact (mul_le_mul_of_nonneg_left (log_power sz.positive he)
      (by positivity : 0 ≤ B * (n : ℝ))).trans_eq (by unfold L; ring)
  unfold total
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (solve _ _ hp sz) rl) wl

private theorem consolidate {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (A k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      D*n*(Real.log (n+1))^k + (B*n*Real.log (n+1) + A*n) ≤
        C*n*(Real.log (n+1))^(k+1) := by
  let t := (Real.log 2)⁻¹
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := inv_pos.mpr h₂
  refine ⟨D*t + B*t^k + A*t^(k+1),by positivity,?_⟩
  intro n hn
  let l := Real.log (n+1)
  have hle : Real.log 2 ≤ l :=
    Real.log_le_log (by norm_num) (by exact_mod_cast show 2 ≤ n+1 by omega)
  have hl : 0 < l := h₂.trans_le hle
  have htl : 1 ≤ t*l := by
    rw [show t = (Real.log 2)⁻¹ by rfl,← div_eq_inv_mul]
    exact (one_le_div h₂).mpr hle
  have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ D*(n:ℝ)*l^k) htl
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ B*(n:ℝ)*l) (one_le_pow₀ (n := k) htl)
  have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ (A:ℝ)*n) (one_le_pow₀ (n := k+1) htl)
  refine (add_le_add h1 (add_le_add h2 h3)).trans_eq ?_
  unfold l
  simp only [mul_pow,pow_succ]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem randomized_total (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) (A : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (P : Request) (n w : ℕ), P.Input → P.net.Spherical →
      P.Size n → w ≤ A*n → AEStronglyMeasurable (fun ω => P.total (S ω) K w) μ →
      Integrable (fun ω => P.total (S ω) K w) μ ∧
      (∫ ω, P.total (S ω) K w ∂μ) ≤ C*n*(Real.log (n+1))^k := by
  obtain ⟨B,hB,round⟩ := round_scaled K hk
  obtain ⟨D,k,hD,solve⟩ := randomized_scaled S ht
  obtain ⟨C,hC,merge⟩ := consolidate hB hD A k
  refine ⟨C,k+1,hC,?_⟩
  intro P n w hp plane sz hw meas
  obtain ⟨int,le⟩ := solve P n hp plane sz
  let extra := B*n*Real.log (n+1) + A*n
  have intExtra : Integrable (fun _ : Ω => extra) μ := integrable_const _
  have major : ∀ᵐ ω ∂μ, P.total (S ω) K w ≤ ((S ω).steps P : ℝ) + extra := by
    filter_upwards [hs P hp plane] with ω ok
    unfold total extra
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (round _ _ _ hp sz ok) (by exact_mod_cast hw))
  have finite : Integrable (fun ω => P.total (S ω) K w) μ := by
    apply (int.add intExtra).mono' meas
    filter_upwards [major] with ω h
    rw [Real.norm_of_nonneg (by unfold total; positivity : 0 ≤ P.total (S ω) K w)]
    exact h
  refine ⟨finite,?_⟩
  refine (integral_mono_ae finite (int.add intExtra) major).trans ?_
  change (∫ ω, ((S ω).steps P : ℝ) + extra ∂μ) ≤ _
  rw [integral_add int intExtra,integral_const,probReal_univ,one_smul]
  exact (add_le_add le le_rfl).trans (merge _ sz.positive)

end ConvexOrthogonal.External.Request
