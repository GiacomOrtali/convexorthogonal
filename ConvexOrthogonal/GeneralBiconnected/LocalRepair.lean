module

public import ConvexOrthogonal.Preliminaries.Flow

/-!
# Local flow repair: capacities and reachable deficits

§5.4, `le:local-flow-repair`. All capacities and supplies, before
and after a change, are integers. Costs and potentials are real.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} (N : Network V A)

/-- Step 1. Negative forward reduced cost implies old saturation, so
choosing the new capacity also covers the case of a capacity decrease. -/
noncomputable def adjust (v f : A → ℤ) (π : V → ℝ) (e : A) :=
  if N.reduced π e < 0 then v e else min (f e) (v e)

variable {N} {u v f : A → ℤ} {π : V → ℝ}

theorem adjust_spec (hf : Bounds u f) (hp : N.Potential u f π) (hv : ∀ e, 0 ≤ v e) :
    Bounds v (N.adjust v f π) ∧ N.Potential v (N.adjust v f π) π ∧
      ∀ e, |N.adjust v f π e - f e| ≤ |v e - u e| := by
  have local_step (e : A) :
      (0 ≤ N.adjust v f π e ∧ N.adjust v f π e ≤ v e) ∧
      ((N.adjust v f π e < v e → 0 ≤ N.reduced π e) ∧
       (0 < N.adjust v f π e → N.reduced π e ≤ 0)) ∧
      |N.adjust v f π e - f e| ≤ |v e - u e| := by
    have he := hf e
    have hx := hv e
    unfold adjust
    split
    next h =>
      have sat : f e = u e := le_antisymm he.2
        (le_of_not_gt (fun hl => (not_le_of_gt h) ((hp e).1 hl)))
      exact ⟨⟨hx, le_rfl⟩, ⟨fun hlt => (lt_irrefl _ hlt).elim, fun _ => h.le⟩, by rw [sat]⟩
    next h =>
      refine ⟨⟨by omega, by omega⟩, ⟨fun _ => le_of_not_gt h, ?_⟩, ?_⟩
      · intro hpos
        exact (hp e).2 (by omega)
      · have : 0 ≤ |v e - u e| := abs_nonneg _
        have := neg_le_abs (v e - u e)
        rw [abs_le]
        omega
  exact ⟨fun e => (local_step e).1, fun e => (local_step e).2.1, fun e => (local_step e).2.2⟩

variable [DecidableEq V] [Fintype A]

/-- Cut cancellation, valid also for loops and parallel arcs. -/
theorem cut_div (N : Network V A) (S : Finset V) {K : Type*} [AddCommGroup K] (g : A → K) :
    ∑ x ∈ S, N.div g x =
      ∑ e, ((if N.src e ∈ S then g e else 0) - (if N.dst e ∈ S then g e else 0)) := by
  unfold div
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

theorem cut_change (N : Network V A) (S : Finset V) (f g : A → ℤ) :
    (∑ x ∈ S, N.div f x) - (∑ x ∈ S, N.div g x) ≤ ∑ e, |g e - f e| := by
  rw [cut_div, cut_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  have := le_abs_self (g e - f e)
  have := neg_le_abs (g e - f e)
  split <;> split <;> omega

variable [Fintype V] {b c : V → ℤ}

def delta (u v : A → ℤ) (b c : V → ℤ) : ℤ :=
  (∑ e, |v e - u e|) + ∑ x, |c x - b x|

def excess (d : V → ℤ) : ℤ := ∑ x, max (d x) 0

omit [DecidableEq V] in
theorem excess_cut (d : V → ℤ) :
    excess d = ∑ x ∈ Finset.univ.filter (fun x => 0 < d x), d x := by
  rw [excess, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split <;> omega

/-- Charging each change on the cut of positive imbalance avoids a
factor of two. This yields an explicit bound by Δ. -/
theorem initial_excess (hf : N.Feasible u b f) (hp : N.Potential u f π)
    (hv : ∀ e, 0 ≤ v e) (c : V → ℤ) :
    excess (N.deficit c (N.adjust v f π)) ≤ delta u v b c := by
  let g := N.adjust v f π
  let S := Finset.univ.filter (fun x => 0 < N.deficit c g x)
  rw [excess_cut]
  have supply : (∑ x ∈ S, (c x - b x)) ≤ ∑ x, |c x - b x| := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    split
    · exact le_abs_self _
    · exact abs_nonneg _
  have flow : (∑ x ∈ S, N.div f x) - (∑ x ∈ S, N.div g x) ≤ ∑ e, |v e - u e| :=
    le_trans (N.cut_change S f g)
      (Finset.sum_le_sum (fun e _ => (adjust_spec hf.1 hp hv).2.2 e))
  simp_rw [hf.2] at flow
  rw [Finset.sum_sub_distrib] at supply
  change (∑ x ∈ S, (c x - N.div g x)) ≤ _
  rw [Finset.sum_sub_distrib, delta]
  omega

/-- Reachability only needs adjacency. Arc identifiers are retained
in the two disjuncts, so this projection need not be used for costs. -/
def Residual (N : Network V A) (u f : A → ℤ) (x y : V) : Prop :=
  ∃ e, (N.src e = x ∧ N.dst e = y ∧ f e < u e) ∨
       (N.dst e = x ∧ N.src e = y ∧ 0 < f e)

omit [Fintype V] in
/-- If no residual arc leaves S, the current net outflow of S is
maximal, even against a possibly fractional feasible flow. -/
theorem closed_cut (hf : Bounds u f) {g : A → ℝ} (hg : N.RealFeasible u b g)
    (S : Finset V) (closed : ∀ x ∈ S, ∀ y, N.Residual u f x y → y ∈ S) :
    ∑ x ∈ S, N.deficit b f x ≤ 0 := by
  have comp : ∑ x ∈ S, N.div g x ≤ ∑ x ∈ S, N.div (lift f) x := by
    rw [cut_div, cut_div]
    apply Finset.sum_le_sum
    intro e _
    by_cases hs : N.src e ∈ S <;> by_cases ht : N.dst e ∈ S
    · simp [hs, ht]
    · have hsat : f e = u e :=
        le_antisymm (hf e).2 (le_of_not_gt (fun h =>
          ht (closed _ hs _ ⟨e, Or.inl ⟨rfl, rfl, h⟩⟩)))
      simpa [hs, ht, lift, hsat] using (hg.1 e).2
    · have hz : f e = 0 :=
        le_antisymm (le_of_not_gt (fun h =>
          hs (closed _ ht _ ⟨e, Or.inr ⟨rfl, rfl, h⟩⟩))) (hf e).1
      simpa [hs, ht, lift, hz] using (hg.1 e).1
    · simp [hs, ht]
  simp_rw [hg.2, div_lift] at comp
  unfold deficit
  rw [Finset.sum_sub_distrib, sub_nonpos]
  exact_mod_cast comp

/-- Step 2 always has a reachable target of negative imbalance. -/
theorem reachable_deficit (hf : Bounds u f) {g : A → ℝ} (hg : N.RealFeasible u b g)
    {s : V} (hs : 0 < N.deficit b f s) :
    ∃ t, Relation.ReflTransGen (N.Residual u f) s t ∧ N.deficit b f t < 0 := by
  classical
  let S := Finset.univ.filter (Relation.ReflTransGen (N.Residual u f) s)
  have mem (x : V) : x ∈ S ↔ Relation.ReflTransGen (N.Residual u f) s x := by simp [S]
  have closed : ∀ x ∈ S, ∀ y, N.Residual u f x y → y ∈ S :=
    fun x hx y h => (mem y).mpr (((mem x).mp hx).tail h)
  by_contra h
  have hn (x) (hx : x ∈ S) : 0 ≤ N.deficit b f x :=
    le_of_not_gt (fun hneg => h ⟨x, (mem x).mp hx, hneg⟩)
  have hs' : s ∈ S := (mem s).mpr .refl
  exact (not_le_of_gt hs) (le_trans (Finset.single_le_sum hn hs') (closed_cut hf hg S closed))

end ConvexOrthogonal.Flow.Network
