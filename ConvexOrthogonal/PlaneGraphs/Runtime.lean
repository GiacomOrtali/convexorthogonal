import ConvexOrthogonal.PlaneGraphs.SolverCall

/-!
# Scaling the external running times (§3.4)

The same constants work uniformly over all problem data satisfying
the cardinality bounds. We keep the graph size and both solver
dimensions distinct throughout.
-/
namespace ConvexOrthogonal.External.Request
open MeasureTheory

structure Size (P : Request) (n : ℕ) : Prop where
  positive : 0 < n
  nodes : P.n ≤ 512 * n
  arcs : P.m ≤ 512 * n

variable {P : Request} {n : ℕ}

theorem log_scale {m : ℕ} (pos : 0 < n) (le : m ≤ 512 * n) :
    Real.log (m + 2) ≤ 10 * Real.log (n + 1) := by
  have hn : (2 : ℝ) ≤ n + 1 := by exact_mod_cast show 2 ≤ n + 1 by omega
  have hm : (m : ℝ) + 2 ≤ 512 * ((n : ℝ)+1) := by
    exact_mod_cast show m+2 ≤ 512*(n+1) by omega
  have hk := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 9
  norm_num at hk
  have hs : (m : ℝ)+2 ≤ (n + 1 : ℝ)^10 := by
    rw [pow_succ]
    exact hm.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at h
  norm_num at h
  exact h

theorem log_power (pos : 0 < n) {ε : ℝ} (he : 0 < ε) :
    Real.log (n+1) ≤ (Real.log 2 + ε⁻¹) * (n : ℝ)^ε := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast pos
  have hn' : 0 < (n : ℝ) := by linarith
  have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' ε)
  rw [Real.log_rpow hn'] at ht
  have ht' : Real.log n ≤ ε⁻¹ * (n : ℝ)^ε := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ he).mpr (by linarith)
  have h₂ : Real.log 2 ≤ Real.log 2 * (n : ℝ)^ε :=
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num))
      (Real.one_le_rpow hn he.le)
  calc
    _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn'.ne'
    _ ≤ _ := by rw [add_mul]; exact add_le_add h₂ ht'

theorem round_scaled (K : Rounder) (hk : KangPayor K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Request) (S : Solver) (n : ℕ), P.Input → P.Size n →
      P.Exact (S.output P) →
      (P.roundSteps S K : ℝ) ≤ B * n * Real.log (n+1) := by
  obtain ⟨C,hC,time⟩ := round_bound K hk
  refine ⟨C*10240,by positivity,?_⟩
  intro P S n hp size ok
  have le : (P.m : ℝ) + P.n ≤ 1024 * (n : ℝ) := by
    have := size.nodes
    have := size.arcs
    exact_mod_cast show P.m + P.n ≤ 1024*n by omega
  have hn : 0 ≤ Real.log (P.n+2) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) P.n
    linarith)
  refine (time P S hp ok).trans ?_
  calc
    _ ≤ C * (1024*(n : ℝ)) * (10 * Real.log (n+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left le hC) (log_scale size.positive size.nodes)
        hn (by positivity)
    _ = _ := by ring

theorem deterministic_scaled (S : Solver) (hs : VanDenBrand S) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Request) (n : ℕ), P.Input → P.Size n →
      (S.steps P : ℝ) ≤ C * (n : ℝ) ^ (1+ε) := by
  obtain ⟨B,hB,time⟩ := hs.2 ε he
  refine ⟨B*(512 : ℝ)^(1+ε),by positivity,?_⟩
  intro P n hp size
  have le : (P.m : ℝ) ≤ 512 * (n : ℝ) := by exact_mod_cast size.arcs
  refine (time P hp).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 512) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le (by positivity)) hB

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem randomized_scaled (S : Ω → Solver) (hs : DongTime μ S) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (P : Request) (n : ℕ), P.Input → P.net.Spherical → P.Size n →
      Integrable (fun ω => ((S ω).steps P : ℝ)) μ ∧
      (∫ ω, ((S ω).steps P : ℝ) ∂μ) ≤ C * n * (Real.log (n+1))^k := by
  obtain ⟨B,k,hB,time⟩ := hs
  refine ⟨B*512*10^k,k,by positivity,?_⟩
  intro P n hp plane size
  obtain ⟨meas,bound⟩ := time P hp plane
  refine ⟨meas,bound.trans ?_⟩
  have le : (P.n : ℝ) ≤ 512 * (n : ℝ) := by exact_mod_cast size.nodes
  have h₀ : 0 ≤ Real.log (P.n+1) := Real.log_nonneg (by simp)
  have hl : Real.log (P.n+1) ≤ 10 * Real.log (n+1) :=
    (Real.log_le_log (by positivity) (by linarith)).trans (log_scale size.positive size.nodes)
  calc
    _ ≤ B * (512*(n : ℝ)) * (10 * Real.log (n+1))^k :=
      mul_le_mul (mul_le_mul_of_nonneg_left le hB) (pow_le_pow_left₀ h₀ hl k)
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end ConvexOrthogonal.External.Request
