import ConvexOrthogonal.PlaneGraphs.OuterTrials
import ConvexOrthogonal.PlaneGraphs.ExpectedTime

/-!
# §3.4, co:14. Running time over all outer walks

These are pointwise estimates. The per-call bounds (including preparation,
decoding, score comparison and storage of a winning witness) are inputs.
They can use a common constant by the uniform size bound in `trial_size`.
Neither the implementation of the cited solvers nor their time bounds are
proved here. All calls can run on a common probability space. No mutual
independence is assumed.
-/
namespace ConvexOrthogonal.Plane.Outer
open MeasureTheory
variable {E : Type} {G : Plane E}

theorem face_count (h : G.Partitions) (deg : ∀ v ∈ G.vertices, v.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    (G.outer :: G.inner).length ≤ G.vertices.length + 2 := by
  have := h.max_edges deg
  rw [List.length_cons]
  omega

variable (h : G.Partitions) (deg : ∀ v ∈ G.vertices, v.length ≤ 4)
  (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
  (pos : 0 < G.vertices.length)

include h deg euler pos in
theorem total_bound (t : List (Dart E) → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (per : ∀ l ∈ G.outer :: G.inner, t l ≤ B) :
    ((G.outer :: G.inner).map t).sum ≤ 3 * (G.vertices.length : ℝ) * B := by
  have count : (G.outer :: G.inner).length ≤ 3 * G.vertices.length := by
    have := face_count h deg euler
    omega
  have le : ((G.outer :: G.inner).length : ℝ) ≤ 3 * (G.vertices.length : ℝ) := by
    exact_mod_cast count
  have ht := ((G.outer :: G.inner).map t).sum_le_length_nsmul B (by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact per l hl)
  rw [List.length_map,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right le hb)

include h deg euler pos in
/-- Use δ = δ(n) with δ(n) → 0 to transfer the deterministic exponent. -/
theorem co_14_deterministic (t : List (Dart E) → ℝ) {C δ : ℝ} (hc : 0 ≤ C)
    (per : ∀ l ∈ G.outer :: G.inner, t l ≤ C * (G.vertices.length : ℝ) ^ (1 + δ)) :
    ((G.outer :: G.inner).map t).sum ≤
      3 * C * (G.vertices.length : ℝ) ^ (2 + δ) := by
  have hn : (0 : ℝ) < G.vertices.length := Nat.cast_pos.mpr pos
  refine (total_bound h deg euler pos t
    (mul_nonneg hc (Real.rpow_nonneg hn.le _)) per).trans_eq ?_
  rw [show (2 : ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add_one hn.ne']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

include h deg euler pos in
/-- The expected quadratic bound keeps exactly the same logarithmic factor. -/
theorem co_14_randomized [IsProbabilityMeasure μ] (t : List (Dart E) → Ω → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (k : ℕ)
    (hi : ∀ l ∈ G.outer :: G.inner, Integrable (t l) μ)
    (per : ∀ l ∈ G.outer :: G.inner,
      (∫ ω, t l ω ∂μ) ≤ C * G.vertices.length * (Real.log (G.vertices.length + 1))^k) :
    (∫ ω, ((G.outer :: G.inner).map (fun l => t l ω)).sum ∂μ) ≤
      3 * C * (G.vertices.length : ℝ)^2 * (Real.log (G.vertices.length + 1))^k := by
  rw [(trial_integral _ t hi).2]
  have hn : (0 : ℝ) ≤ G.vertices.length := Nat.cast_nonneg _
  have log : 0 ≤ Real.log (G.vertices.length + 1) := Real.log_nonneg (by simp)
  refine (total_bound h deg euler pos _ (mul_nonneg (mul_nonneg hc hn)
    (pow_nonneg log k)) per).trans_eq ?_
  ring

end ConvexOrthogonal.Plane.Outer
