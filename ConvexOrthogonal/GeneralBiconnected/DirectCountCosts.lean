import ConvexOrthogonal.GeneralBiconnected.DirectCountFast
import ConvexOrthogonal.PlaneGraphs.Runtime

/-! §5.4 th:general-variable-embedding. One independent solve per
weak component. Count the total size of the simple feasible requests
and include both deterministic optimization and integral rounding. -/
namespace ConvexOrthogonal.SPQR.Mixed.Machine
open External

variable {S : Solver} {R : Rounder}

def componentCosts (S : Solver) (R : Rounder) (m : ℕ) : Set ℕ :=
  {t | ∃ ps : List Request, (∀ P ∈ ps, P.Input) ∧ (ps.map Request.m).sum ≤ 8*m ∧
    t ≤ 100*m + (ps.map fun P => S.steps P + P.roundSteps S R).sum}

noncomputable def componentTime (S : Solver) (R : Rounder) (m : ℕ) :=
  sSup (componentCosts S R m)

private theorem component_one (hs : VanDenBrand S) (hr : KangPayor R)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Request, P.Input →
      ((S.steps P + P.roundSteps S R : ℕ) : ℝ) ≤ C * (P.m : ℝ) * (P.m : ℝ)^ε := by
  obtain ⟨A,a,solve⟩ := hs.2 ε pos
  obtain ⟨B,b,round⟩ := Request.round_scaled R hr
  have lg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨A + B*(Real.log 2 + ε⁻¹),by positivity,?_⟩
  intro P hp
  have pm : 0 < P.m := hp.1.trans_le hp.2.1
  have size : P.Size P.m := ⟨pm,hp.2.1.trans (by omega),by omega⟩
  rw [Nat.cast_add]
  refine (add_le_add (solve P hp) ((round P S P.m hp size (hs.1 P hp)).trans
    (mul_le_mul_of_nonneg_left (Request.log_power pm pos) (by positivity)))).trans ?_
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by ring)

private theorem component_sum {ε C : ℝ} (pos : 0 < ε) (nn : 0 ≤ C)
    (one : ∀ P : Request, P.Input →
      ((S.steps P + P.roundSteps S R : ℕ) : ℝ) ≤ C * (P.m : ℝ) * (P.m : ℝ)^ε)
    (m : ℕ) (ps : List Request) (valid : ∀ P ∈ ps, P.Input)
    (size : (ps.map Request.m).sum ≤ 8*m) :
    ((ps.map fun P => S.steps P + P.roundSteps S R).sum : ℝ) ≤
      C * ((ps.map Request.m).sum : ℝ) * (8 * (m : ℝ))^ε := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    rw [List.map_cons,List.sum_cons] at size
    have le : P.m ≤ 8*m := (Nat.le_add_right _ _).trans size
    have first := (one P (valid P List.mem_cons_self)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg P.m) (show (P.m : ℝ) ≤ 8*m by exact_mod_cast le) pos.le)
      (by positivity))
    have tail := ih (fun Q h => valid Q (List.mem_cons_of_mem _ h)) ((Nat.le_add_left _ _).trans size)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_add P.m]
    refine (add_le_add first tail).trans ?_
    exact le_of_eq (by ring)

theorem component_bound (hs : VanDenBrand S) (hr : KangPayor R)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ t ∈ componentCosts S R m, (t : ℝ) ≤ C * (m : ℝ)^(1+ε) := by
  obtain ⟨A,a,one⟩ := component_one hs hr pos
  refine ⟨100 + A*8*8^ε,by positivity,?_⟩
  rintro m t ⟨ps,valid,size,work⟩
  have le : ((ps.map Request.m).sum : ℝ) ≤ 8*m := by exact_mod_cast size
  have cost := (component_sum pos a one m ps valid size).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le a) (by positivity))
  have base : (m : ℝ) ≤ (m : ℝ) * (m : ℝ)^ε := by
    by_cases z : m = 0
    · simp [z]
    have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h pos.le)
  refine (Nat.cast_le (α := ℝ) |>.mpr work).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left base (by norm_num : (0:ℝ) ≤ 100)) cost).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add_of_nonneg (by positivity) (by positivity) pos.le,Real.rpow_one]
  exact le_of_eq (by ring)

theorem component_bounded (hs : VanDenBrand S) (hr : KangPayor R) (m : ℕ) :
    BddAbove (componentCosts S R m) := by
  obtain ⟨C,_,bound⟩ := component_bound hs hr (by norm_num : (0:ℝ) < 1)
  obtain ⟨k,hk⟩ := exists_nat_gt (C * (m : ℝ)^(1+(1:ℝ)))
  exact ⟨k,fun t ht => Nat.cast_le (α := ℝ) |>.mp ((bound m t ht).trans hk.le)⟩

theorem component_almost (hs : VanDenBrand S) (hr : KangPayor R) :
    AlmostLinear (componentTime S R) := by
  intro ε pos
  obtain ⟨C,nn,bound⟩ := component_bound hs hr pos
  refine ⟨C,nn,?_⟩
  intro m
  have ne : (componentCosts S R m).Nonempty := ⟨0,[],by simp⟩
  exact bound m _ (Nat.sSup_mem ne (component_bounded hs hr m))

theorem component_time (hs : VanDenBrand S) (hr : KangPayor R)
    {t m q : ℕ} (size : q ≤ m) (ps : List Request)
    (valid : ∀ P ∈ ps, P.Input) (total : (ps.map Request.m).sum ≤ 8*q)
    (work : t ≤ 100*q + (ps.map fun P => S.steps P + P.roundSteps S R).sum) :
    t ≤ componentTime S R m :=
  le_csSup (component_bounded hs hr m)
    ⟨ps,valid,total.trans (Nat.mul_le_mul_left _ size),
      work.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)⟩

open Direction Finset

/-- All direct calls, including O(m) processing per attempted choice,
plus O(n) for preprocessing, the remaining table updates and closure.
The constant is uniform over all inputs, graphs and schedules. -/
theorem direct_total (hs : VanDenBrand S) (hr : KangPayor R) (extra : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N E V : Type} {D : Data N E V} {L : Ports D}
        [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
        {K : N → Type} [∀ i, DecidableEq (K i)] {ds : List (Direction D.tree)}
        (I : Machine K D L) (B : Skeletons D ds) (s : Slots D.tree)
        (order : List (Direction D.tree)) (ns : List N) {n : ℕ},
      (∀ i h, (I.outgoing B i h).Located) →
      (∑ i ∈ rigidNodes D ns, B.size i) ≤ 8*n →
      ((I.directFast B s order ns (fun m => componentTime S R (1000*m)) extra +
        extra*n : ℕ) : ℝ) ≤ C * (n : ℝ)^(5+ε) := by
  obtain ⟨C,nn,price⟩ := (component_almost hs hr).scale 1000 ε pos
  refine ⟨fastFactor C ε extra + extra,by unfold fastFactor; positivity,?_⟩
  intro N E V D L _ _ _ K _ ds I B s order ns n loc lin
  have high : (n : ℝ) ≤ (n : ℝ)^(5+ε) := by
    by_cases zero : n = 0
    · subst n; rw [Nat.cast_zero]; positivity
    have one : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one
      ((by norm_num : (1:ℝ) ≤ 5).trans (le_add_of_nonneg_right pos.le)))
  rw [Nat.cast_add,Nat.cast_mul,add_mul]
  exact add_le_add (I.direct_fast B s order ns _ extra loc lin pos nn price)
    (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _))

end ConvexOrthogonal.SPQR.Mixed.Machine
