import ConvexOrthogonal.PlaneGraphs.AugmentedOptimum

/-! §5.4 Balancing leaf. The original arcs do not touch the new node.
Only the auxiliary network connects it to the old vertices. No equality
between total supply and demand is required at a base configuration. -/
namespace ConvexOrthogonal.Flow.Network
variable {V A E : Type} [Fintype V] [Fintype A]

def leaf (N : Network V A) : Network (V ⊕ Unit) A :=
  ⟨Sum.inl ∘ N.src,Sum.inl ∘ N.dst,N.cost⟩

def balance (b : V → ℤ) : V ⊕ Unit → ℤ := Sum.elim b (fun _ => -(∑ x, b x))

theorem balance_sum (b : V → ℤ) : ∑ x, balance b x = 0 := by
  rw [Fintype.sum_sum_type]
  simp [balance]

theorem balance_delta (u v : A → ℤ) (b c : V → ℤ) :
    delta u v (balance b) (balance c) ≤ 2 * delta u v b c := by
  unfold delta
  rw [Fintype.sum_sum_type]
  simp only [balance, Sum.elim_inl,Sum.elim_inr, Fintype.sum_unique]
  have h := Finset.abs_sum_le_sum_abs (fun x => c x - b x) Finset.univ
  rw [Finset.sum_sub_distrib] at h
  have ha : 0 ≤ ∑ e, |v e - u e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ ∑ x, |c x - b x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [show -(∑ x, c x) - -(∑ x, b x) = -((∑ x,c x) - ∑ x,b x) by ring, abs_neg]
  omega

theorem balance_excess (b : V → ℤ) : excess (balance b) ≤ ∑ x, |b x| := by
  unfold excess
  rw [Fintype.sum_sum_type]
  simp only [balance, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rcases le_total (0 : ℤ) (∑ x, b x) with h | h
  · rw [max_eq_right (by omega : -(∑ x, b x) ≤ 0), add_zero]
    exact Finset.sum_le_sum fun x _ => max_le (le_abs_self _) (abs_nonneg _)
  · rw [max_eq_left (by omega : 0 ≤ -(∑ x, b x)), ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    have := neg_le_abs (b x)
    have := abs_nonneg (b x)
    omega

variable [DecidableEq V] {N : Network V A} {b : V → ℤ} {u : A → ℤ}

omit [Fintype V] in
theorem leaf_div {K : Type} [AddCommGroup K] (f : A → K) (x : V) :
    N.leaf.div f (.inl x) = N.div f x := by simp [leaf,div]

theorem leaf_real {r : A → ℝ} :
    N.leaf.RealFeasible u (balance b) r ↔ N.RealFeasible u b r := by
  constructor
  · exact fun h => ⟨h.1,fun x => by rw [← leaf_div]; exact h.2 (.inl x)⟩
  · intro h
    have hz : ∑ x, (b x : ℝ) = 0 := by
      exact (Finset.sum_congr rfl fun x _ => (h.2 x).symm).trans (N.sum_div r)
    refine ⟨h.1,?_⟩
    rintro (x|x)
    · rw [leaf_div]; exact h.2 x
    · simp [leaf,div,balance,hz]

theorem leaf_optimal {f : A → ℤ} (h : N.leaf.Optimal u (balance b) f) :
    N.Optimal u b f := by
  refine ⟨⟨h.1.1,fun x => ?_⟩,fun r hr => h.2 r (leaf_real.mpr hr)⟩
  rw [← leaf_div]
  exact h.1.2 (.inl x)

variable [Fintype E] {H : Network (V ⊕ Unit) E}

theorem balance_decision (N : Network V A) (conn : H.Connected)
    {B : ℤ} (hB : (∑ x, |b x|) ≤ B) (hu : ∀ a, 0 ≤ u a)
    (hc : ∀ a, 0 ≤ N.cost a) {U : A → ℤ} (upper : ∀ a, u a ≤ U a)
    (price : ∀ e, H.cost e = N.gamma U + 1) :
    (∃ f g, N.leaf.AugOptimal H u B (balance b) f g) ∧
      ∀ f g, N.leaf.AugOptimal H u B (balance b) f g →
        ((∀ e, g e = 0) ∧ N.Optimal u b f) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ r, N.RealFeasible u b r) := by
  obtain ⟨ex,ok⟩ := augmented_decision N.leaf conn (balance_sum b)
    (le_trans (balance_excess b) hB) hu hc upper price
  refine ⟨ex,fun f g h => ?_⟩
  rcases ok f g h with ⟨zero,opt⟩ | ⟨nonzero,no⟩
  · exact .inl ⟨zero,leaf_optimal opt⟩
  · exact .inr ⟨nonzero,fun ⟨r,hr⟩ => no ⟨r,leaf_real.mpr hr⟩⟩

end ConvexOrthogonal.Flow.Network
