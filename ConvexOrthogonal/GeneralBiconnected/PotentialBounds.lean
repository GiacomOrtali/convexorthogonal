module

public import ConvexOrthogonal.GeneralBiconnected.Repair

/-!
# Artificial arc flows and numerical bounds (§5.4)

A sublevel cut of the potential avoids a path-and-cycle decomposition:
every arc carrying positive flow goes from lower to higher (or equal)
potential, strictly higher for an arc of positive cost.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
variable {N : Network V A} {u f : A → ℤ} {π : V → ℝ} {b : V → ℤ}

omit [DecidableEq V] in
theorem cut_le_excess (S : Finset V) (d : V → ℤ) :
    ∑ x ∈ S, d x ≤ excess d := by
  have le : ∑ x ∈ S, d x ≤ ∑ x ∈ S, max (d x) 0 :=
    Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  exact le_trans le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _))

theorem divergence_bound (N : Network V A) (f : A → ℤ) (hb : ∑ x, b x = 0) :
    excess (N.div f) ≤ excess b + excess (N.deficit b f) := by
  have hz : (∑ x, N.deficit b f x) = 0 := by
    simp [deficit, Finset.sum_sub_distrib, hb, sum_div]
  have eq : excess b + excess (N.deficit b f) =
      excess b + excess (N.deficit b f) - ∑ x, N.deficit b f x := by rw [hz, sub_zero]
  rw [eq]
  unfold excess
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold deficit
  omega

theorem positive_cost_flow_le (hf : Bounds u f) (hp : N.Potential u f π)
    (hc : ∀ a, 0 ≤ N.cost a) {e : A} (he : 0 < N.cost e) :
    f e ≤ excess (N.div f) := by
  classical
  let S := Finset.univ.filter (fun x => π x ≤ π (N.src e))
  have mem (x) : x ∈ S ↔ π x ≤ π (N.src e) := by simp [S]
  by_cases pos : 0 < f e
  · have hs : N.src e ∈ S := (mem _).mpr le_rfl
    have ht : N.dst e ∉ S := by
      intro h
      have hpot := (hp e).2 pos
      unfold reduced at hpot
      linarith [(mem _).mp h]
    apply le_trans _ (cut_le_excess S (N.div f))
    rw [cut_div]
    let net := fun a => ((if N.src a ∈ S then f a else 0) -
      (if N.dst a ∈ S then f a else 0))
    have hnet (a) : 0 ≤ net a := by
      have ha := (hf a).1
      unfold net
      split <;> split <;> try omega
      next hx hy =>
        by_contra neg
        have hpot := (hp a).2 (by omega)
        unfold reduced at hpot
        exact hx ((mem _).mpr (by linarith [hc a, (mem _).mp hy]))
    have := Finset.single_le_sum (f := net) (fun a _ => hnet a) (Finset.mem_univ e)
    have eq : net e = f e := by simp [net, hs, ht]
    exact le_trans (le_of_eq eq.symm) this
  · exact le_trans (le_of_not_gt pos) (Finset.sum_nonneg (fun _ _ => le_max_right _ _))

/-- Uniform choice of B: a positive-cost artificial arc cannot saturate
if B exceeds the sum of positive supply and current positive imbalance. -/
theorem artificial_free (hf : Bounds u f) (hp : N.Potential u f π)
    (hc : ∀ a, 0 ≤ N.cost a) (hb : ∑ x, b x = 0)
    {e : A} (he : 0 < N.cost e)
    (hB : excess b + excess (N.deficit b f) < u e) : f e < u e :=
  lt_of_le_of_lt (positive_cost_flow_le hf hp hc he)
    (lt_of_le_of_lt (N.divergence_bound f hb) hB)

omit [Fintype A] [Fintype V] [DecidableEq V] in
theorem potential_gap (hp : N.Potential u f π)
    {a c : A} (ha : f a < u a) (hc : f c < u c)
    (src : N.src c = N.dst a) (dst : N.dst c = N.src a) (price : N.cost c = N.cost a) :
    |π (N.dst a) - π (N.src a)| ≤ N.cost a := by
  have h1 := (hp a).1 ha
  have h2 := (hp c).1 hc
  unfold reduced at h1 h2
  rw [src, dst, price] at h2
  rw [abs_le]
  constructor <;> linarith

omit [Fintype A] [Fintype V] [DecidableEq V] in
theorem normalize_potential (hp : N.Potential u f π) (m : ℝ) :
    N.Potential u f (fun x => π x - m) := by
  have eq (a : A) : N.reduced (fun x => π x - m) a = N.reduced π a := by
    unfold reduced
    ring
  intro a
  rw [eq]
  exact hp a

end ConvexOrthogonal.Flow.Network
