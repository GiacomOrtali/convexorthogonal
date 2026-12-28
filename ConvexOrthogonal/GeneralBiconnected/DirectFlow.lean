import ConvexOrthogonal.PlaneGraphs.RequestFor

/-!
# Solving one balanced weak component (§5.4, §3.4)

Use both orientations of a spanning tree and the actual capacities of
this choice for the penalty. A second subdivision allows the original
graph to have loops as well as parallel arcs. The only external algorithms
are the deterministic exact solver and circulation rounding from §3.4.
-/
namespace ConvexOrthogonal.Flow.Network.Direct
open External
noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  {N : Network V A} {u : A → ℤ} {b : V → ℤ}

omit [DecidableEq V] in
theorem penalty_bounds (data : N.SmallData u b 12) :
    excess b ≤ 12 * (Fintype.card V : ℤ) ∧
    ∃ c : ℕ, N.gamma u = (c : ℝ) ∧ c ≤ 144 * Fintype.card A := by
  constructor
  · have le (x) : max (b x) 0 ≤ 12 := by
      have := (le_abs_self (b x)).trans (data.2 x)
      omega
    calc
      _ ≤ ∑ _x : V, (12 : ℤ) := Finset.sum_le_sum (fun x _ => le x)
      _ = _ := by simp [mul_comm]
  · choose c hc hle using fun a => (data.1 a).2.2
    refine ⟨∑ a, c a * (u a).toNat, ?_, ?_⟩
    · simp only [gamma,value,lift,Nat.cast_sum,Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [hc, ← Int.cast_natCast (u a).toNat, Int.toNat_of_nonneg (data.1 a).1]
    · calc
        _ ≤ ∑ _a : A, (144 : ℕ) := by
          apply Finset.sum_le_sum
          intro a _
          have := (data.1 a).2.1
          exact Nat.mul_le_mul (hle a) (show (u a).toNat ≤ 12 by omega)
        _ = _ := by simp [mul_comm]

section Tree
variable [DecidableEq A] {r : V} (T : N.Spanning r)

abbrev Extra (r : V) := {x : V // x ≠ r} ⊕ {x : V // x ≠ r}

def treeNet (u : A → ℤ) := N.combine (T.artificial (N.gamma u + 1))

def treeCap (r : V) (u : A → ℤ) (b : V → ℤ) : A ⊕ Extra r → ℤ :=
  Sum.elim u (fun _ => excess b)

def job (u : A → ℤ) (b : V → ℤ) : Request :=
  (treeNet T u).subdivide.request (duplicate (treeCap r u b)) (zeroExtend _ b)

theorem job_size (u : A → ℤ) (b : V → ℤ) :
    (job T u b).m ≤ 8 * (Fintype.card V + Fintype.card A) := by
  unfold job
  rw [request_m,Fintype.card_sum,Fintype.card_sum,Spanning.count]
  omega

theorem job_input (size : 2 ≤ Fintype.card V) (bal : ∑ x, b x = 0)
    (data : N.SmallData u b 12) : (job T u b).Input := by
  let M := treeNet T u
  let U := treeCap r u b
  let m := Fintype.card (A ⊕ Extra r)
  have he : m = Fintype.card A + 2 * (Fintype.card V - 1) := by
    unfold m Extra
    rw [Fintype.card_sum, Spanning.count]
  have many : Fintype.card V ≤ m := by omega
  have pm : Fintype.card ((A ⊕ Extra r) ⊕ (A ⊕ Extra r)) = 2 * m := by
    rw [Fintype.card_sum,two_mul]
  have pn : Fintype.card (V ⊕ (A ⊕ Extra r)) = Fintype.card V + m :=
    Fintype.card_sum
  have loop : M.subdivide.Loopless := by rintro (a|a) <;> simp [subdivide]
  refine request_input M.subdivide _ _ (by rw [pn]; omega)
    (by rw [pn,pm]; omega) loop.simple ?_ ?_
  · obtain ⟨cap, c, price, bound⟩ := penalty_bounds data
    let k := 48 * (2 * (2 * m)) + 4
    have hu : N.SmallData u b k := data.mono (by unfold k; omega)
    have hcap : excess b ≤ (k : ℤ) := by unfold k; omega
    have hc : N.gamma u + 1 ≤ (k : ℝ) := by
      rw [price]
      exact_mod_cast show c + 1 ≤ k by unfold k; omega
    rw [pm]
    exact (hu.augment T hcap hc ⟨c,price⟩).split.split
  · obtain ⟨g,hg⟩ := augmented_feasible (T.connected (N.gamma u + 1)) bal
      le_rfl (u := u) (N := N) (fun a => (data.1 a).1)
    exact ⟨_,(subdivide_real _).mpr (augmented_iff.mp hg).real⟩

def answer (u : A → ℤ) (b : V → ℤ) (S : Solver) (K : Rounder) : A ⊕ Extra r → ℤ :=
  ((treeNet T u).subdivide.answer (duplicate (treeCap r u b)) (zeroExtend _ b) S K)
    ∘ Sum.inl

theorem answer_opt (u : A → ℤ) (b : V → ℤ) (S : Solver) (K : Rounder)
    (hs : VanDenBrand S) (hk : KangPayor K) (hp : (job T u b).Input) :
    let w := answer T u b S K
    N.AugOptimal (T.artificial (N.gamma u + 1)) u (excess b) b
      (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  intro w
  have opt : (treeNet T u).Optimal (treeCap r u b) b w :=
    recover_integral (answer_optimal _ _ _ S K hp (hs.1 _ hp) hk)
  have ew : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  rw [ew] at opt
  exact aug_optimal_of_combined opt

end Tree

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem cost_nonneg (data : N.SmallData u b 12) (a : A) : 0 ≤ N.cost a := by
  obtain ⟨c,hc,_⟩ := (data.1 a).2.2
  rw [hc]
  positivity

theorem trivial_opt (data : N.SmallData u b 12) (bal : ∑ x, b x = 0)
    (tiny : Fintype.card V ≤ 1) : N.Optimal u b (fun _ => 0) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp tiny
  refine ⟨⟨fun a => ⟨le_rfl,(data.1 a).1⟩, ?_⟩, ?_⟩
  · intro x
    let choice : Unique V := { default := x, uniq := fun _ => Subsingleton.elim _ _ }
    have be : b x = 0 := by
      rw [Subsingleton.elim x (default : V)]
      exact (Fintype.sum_unique b).symm.trans bal
    simp [div, be]
  · intro g hg
    have h : 0 ≤ N.value g :=
      Finset.sum_nonneg fun a _ => mul_nonneg (cost_nonneg data a) (hg.1 a).1
    simpa [value,lift] using h

/-- Each component contributes at most one call. The test only reads the
rounded integral flows on artificial arcs. -/
inductive LocalRun (N : Network V A) (u : A → ℤ) (b : V → ℤ) (S : Solver) (K : Rounder) :
    List Request → Option (A → ℤ) → Prop where
  | tiny (h : Fintype.card V ≤ 1) : LocalRun N u b S K [] (some (fun _ => 0))
  | tree [DecidableEq A] {r : V} (T : N.Spanning r)
      (hp : (job T u b).Input) (result : Option (A → ℤ))
      (ok : (∀ e, answer T u b S K (.inr e) = 0) →
        result = some (answer T u b S K ∘ Sum.inl))
      (bad : (¬∀ e, answer T u b S K (.inr e) = 0) → result = none) :
      LocalRun N u b S K [job T u b] result

structure Local (N : Network V A) (u : A → ℤ) (b : V → ℤ) (S : Solver) (K : Rounder) where
  calls : List Request
  result : Option (A → ℤ)
  ran : LocalRun N u b S K calls result
  valid : ∀ P ∈ calls, P.Input
  small : (calls.map Request.m).sum ≤ 8 * (Fintype.card V + Fintype.card A)
  reject : result = none → ¬∃ f, N.Feasible u b f
  optimal : ∀ f, result = some f → N.Optimal u b f

theorem run_local (S : Solver) (K : Rounder) (hs : VanDenBrand S) (hk : KangPayor K)
    (data : N.SmallData u b 12) (bal : ∑ x, b x = 0) (conn : ∀ x y, N.Joined x y) :
    Nonempty (Local N u b S K) := by
  classical
  by_cases tiny : Fintype.card V ≤ 1
  · refine ⟨⟨[],some (fun _ => 0),.tiny tiny,by simp,by simp,by simp,?_⟩⟩
    rintro f h
    cases h
    exact trivial_opt data bal tiny
  have size : 2 ≤ Fintype.card V := by omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨T⟩ := spanning_exists N conn r
  have hp := job_input T size bal data
  have opt := answer_opt T u b S K hs hk hp
  have hB : 0 ≤ excess b := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have valid : ∀ P ∈ [job T u b], P.Input := by simpa using hp
  have small : ([job T u b].map Request.m).sum ≤ 8 * (Fintype.card V + Fintype.card A) :=
    by simpa using job_size T u b
  by_cases ok : ∀ e, answer T u b S K (.inr e) = 0
  · refine ⟨⟨_,_,.tree T hp _ (fun _ => rfl) (fun h => (h ok).elim),
      valid,small,by simp,?_⟩⟩
    intro f h
    cases h
    exact opt.restrict hB ok
  · refine ⟨⟨_,none,.tree T hp _ (fun h => (ok h).elim) (fun _ => rfl),
      valid,small,?_,by simp⟩⟩
    rintro _ ⟨f,hf⟩
    exact ok ((opt.avoids_iff hB (cost_nonneg data) (U := u) (fun _ => le_rfl)
      (fun _ => rfl)).mpr ⟨_,hf.real⟩)

end
end ConvexOrthogonal.Flow.Network.Direct
