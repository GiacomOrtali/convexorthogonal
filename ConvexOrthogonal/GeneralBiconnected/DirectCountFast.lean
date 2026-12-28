import ConvexOrthogonal.GeneralBiconnected.DirectCountTotal
import ConvexOrthogonal.PlaneGraphs.Runtime

/-! §5.4 th:general-variable-embedding. Sum the
deterministic almost-linear solver's time envelope over all attempted
choices. The constant may depend on ε but does not depend on the input. -/
namespace ConvexOrthogonal.SPQR.Mixed.Machine
open Direction Finset

/-- An almost-linear bound per network. The size argument can be an
upper bound on the actual size, so no monotonicity of T is needed. -/
def AlmostLinear (T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (T m : ℝ) ≤ C * (m : ℝ)^(1+ε)

theorem AlmostLinear.scale {T : ℕ → ℕ} (h : AlmostLinear T) (c : ℕ) :
    AlmostLinear (fun m => T (c*m)) := by
  intro ε pos
  obtain ⟨C,nn,bound⟩ := h ε pos
  refine ⟨C * (c : ℝ)^(1+ε),by positivity,?_⟩
  intro m
  refine (bound (c*m)).trans ?_
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_assoc]

noncomputable def fastFactor (C ε : ℝ) (extra : ℕ) : ℝ :=
  (Outputs.directFactor : ℝ) * 8^4 * (C + extra) * 8^(1+ε)

variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {K : N → Type} [∀ i, DecidableEq (K i)] {ds : List (Direction D.tree)}
    (I : Machine K D L) (B : Skeletons D ds) (s : Slots D.tree)
    (order : List (Direction D.tree)) (ns : List N) (T : ℕ → ℕ) (extra : ℕ)

def directFast :=
  ∑ i ∈ rigidNodes D ns, I.directAt B s order i * (T (B.size i) + extra * B.size i)

theorem direct_fast {n : ℕ}
    (loc : ∀ i h, (I.outgoing B i h).Located)
    (lin : (∑ i ∈ rigidNodes D ns, B.size i) ≤ 8*n)
    {ε C : ℝ} (pos : 0 < ε) (nn : 0 ≤ C)
    (price : ∀ m : ℕ, (T m : ℝ) ≤ C * (m : ℝ)^(1+ε)) :
    (I.directFast B s order ns T extra : ℝ) ≤ fastFactor C ε extra * (n : ℝ)^(5+ε) := by
  have work (m : ℕ) (hm : m ≤ 8*n) :
      ((T m + extra * m : ℕ) : ℝ) ≤ (C+extra) * ((8:ℝ)*n)^(1+ε) := by
    have le : (m : ℝ) ≤ (m : ℝ)^(1+ε) := by
      by_cases z : m = 0
      · subst m; rw [Nat.cast_zero]; positivity
      have one : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      exact (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le one (le_add_of_nonneg_right pos.le))
    rw [Nat.cast_add,Nat.cast_mul]
    refine (add_le_add (price m) (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg extra))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) (by positivity)) (by positivity)
  have calls : (I.directAttempts B s order ns : ℝ) ≤
      (Outputs.directFactor : ℝ) * (8*n)^4 := by
    exact_mod_cast I.direct_bounds B s order ns loc lin
  calc
    _ ≤ (I.directAttempts B s order ns : ℝ) * ((C+extra) * ((8:ℝ)*n)^(1+ε)) := by
      rw [directFast,directAttempts,Nat.cast_sum,Nat.cast_sum,sum_mul]
      apply sum_le_sum
      intro i hi
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left
        (work _ ((single_le_sum (f:=B.size) (fun _ _ => Nat.zero_le _) hi).trans lin))
        (Nat.cast_nonneg _)
    _ ≤ (Outputs.directFactor : ℝ) * (8*n)^4 * ((C+extra) * ((8:ℝ)*n)^(1+ε)) :=
      mul_le_mul_of_nonneg_right calls (by positivity)
    _ = _ := by
      have p : (n : ℝ)^(5+ε) = (n : ℝ)^4 * (n : ℝ)^(1+ε) := by
        rw [show (5:ℝ)+ε = (↑(4:ℕ) : ℝ) + (1+ε) by norm_num; ring,
          Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
          Real.rpow_natCast]
      rw [p,Real.mul_rpow (by positivity) (by positivity),fastFactor]
      ring

/-- Uniform in the graph and in both sweeps of the machine. -/
theorem direct_almost_fifth (h : AlmostLinear T) (c : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
      ∀ (I : Machine K D L) (B : Skeletons D ds) (s : Slots D.tree)
        (order : List (Direction D.tree)) (ns : List N) (n : ℕ),
      (∀ i h, (I.outgoing B i h).Located) →
      (∑ i ∈ rigidNodes D ns, B.size i) ≤ 8*n →
      (I.directFast B s order ns (fun m => T (c*m)) extra : ℝ) ≤ A * (n : ℝ)^(5+ε) := by
  intro ε pos
  obtain ⟨C,nn,price⟩ := h.scale c ε pos
  refine ⟨fastFactor C ε extra,by unfold fastFactor; positivity,?_⟩
  exact fun I B s order ns _ loc lin => I.direct_fast B s order ns _ extra loc lin pos nn price

end ConvexOrthogonal.SPQR.Mixed.Machine
