import ConvexOrthogonal.PlaneGraphs.AllTrialsSweep

/-! §3.4 co:14. Sum the measured generated-file calls and the extra
scans. Randomized calls may all use the same source of randomness.
-/
namespace ConvexOrthogonal.Plane.Outer.Batch
open Report MeasureTheory
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E : Type} [DecidableEq E] {G : Plane E}

omit [DecidableEq E] in
theorem total (h : Source G) (t : Face G → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ l, t l ≤ B) :
    ((visits G).map t).sum ≤ 3 * (G.vertices.length : ℝ) * B := by
  have n := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  have hc := face_count h.part h.upper h.euler
  have u : (visits G).length ≤ 3 * G.vertices.length := by
    rw [visits,List.length_attach]
    omega
  have le : ((visits G).length : ℝ) ≤ 3 * (G.vertices.length : ℝ) := by
    exact_mod_cast u
  have ht := ((visits G).map t).sum_le_length_nsmul B (by
    intro x hx
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
    exact bound l)
  rw [List.length_map,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right le hb)

theorem co_14_files (S : External.Solver) (K : External.Rounder)
    (hs : External.VanDenBrand S) (hk : External.KangPayor K) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (h : Source G) (a : G.Numbers), Certified h a S K ∧
        elapsed h a S K ≤ C * (G.vertices.length : ℝ)^(2+ε) := by
  obtain ⟨C,hC,time⟩ := th_fixed_files S K hs hk ε he
  refine ⟨3*(C+230),by positivity,?_⟩
  intro E _ G h a
  refine ⟨certify h a S K (fun l => (time (domain h l) a true).2.1),?_⟩
  have n := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  have hn : (0 : ℝ) < G.vertices.length := Nat.cast_pos.mpr n
  have hu : (1 : ℝ) ≤ G.vertices.length := by exact_mod_cast n
  have per (l : Face G) : fixed h a S K l + localWork l ≤
      (C+230) * (G.vertices.length : ℝ)^(1+ε) := by
    have t := (time (domain h l) a true).2.2
    rw [vertex_count] at t
    rw [add_mul]
    refine add_le_add t ?_
    have work : (localWork l : ℝ) ≤ 230 * (G.vertices.length : ℝ) := by
      exact_mod_cast local_bound l h
    rw [Real.rpow_add hn,Real.rpow_one]
    exact work.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hn.le (Real.one_le_rpow hu he.le)) (by norm_num))
  refine (total h _ (by positivity) per).trans_eq ?_
  rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring,Real.rpow_add_one hn.ne']
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Measured (h : Source G) (a : G.Numbers) (S : Ω → External.Solver)
    (K : External.Rounder) (μ : Measure Ω) :=
  ∀ l : Face G, AEStronglyMeasurable (fun ω => fixed h a (S ω) K l) μ

omit [IsProbabilityMeasure μ] in
private theorem simultaneously {A : Type} (ls : List A) (P : A → Ω → Prop)
    (ok : ∀ l, ∀ᵐ ω ∂μ, P l ω) : ∀ᵐ ω ∂μ, ∀ l ∈ ls, P l ω := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    filter_upwards [ok l,ih] with ω hl tail
    simpa using And.intro hl tail

private theorem scale (n : ℕ) (hn : 0 < n) (k : ℕ) :
    230 * (n : ℝ) ≤ (230 / (Real.log 2)^k) * n * (Real.log (n+1))^k := by
  have h : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have t : (2 : ℝ) ≤ n+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have l := Real.log_le_log (by norm_num) t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le l k) (by positivity))
  apply le_of_eq
  field_simp

theorem co_14_files_expected (S : Ω → External.Solver) (K : External.Rounder)
    (hs : External.Dong μ S) (ht : External.DongTime μ S) (hk : External.KangPayor K) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (h : Source G) (a : G.Numbers), (∀ᵐ ω ∂μ, Certified h a (S ω) K) ∧
       (Measured h a S K μ →
        Integrable (fun ω => elapsed h a (S ω) K) μ ∧
        (∫ ω, elapsed h a (S ω) K ∂μ) ≤
          C * (G.vertices.length : ℝ)^2 * (Real.log (G.vertices.length+1))^k) := by
  obtain ⟨C,k,hC,time⟩ := th_fixed_files_expected S K hs ht hk
  let D := 230 / (Real.log 2)^k
  have hD : 0 ≤ D := by
    have h : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    unfold D
    positivity
  refine ⟨3*(C+D),k,by positivity,?_⟩
  intro E _ G h a
  have n := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  constructor
  · let P := fun (l : Face G) ω => (call h a l).Optimal (build G l.1).2 true (S ω) K
    have ok : ∀ l, ∀ᵐ ω ∂μ, P l ω := fun l => (time (domain h l) a true).2.1
    filter_upwards [simultaneously (visits G) P ok] with ω all
    exact certify _ _ _ _ (fun l => all l (List.mem_attach _ _))
  intro meas
  let t := fun (l : Face G) ω => fixed h a (S ω) K l + localWork l
  let B := (C+D) * G.vertices.length * (Real.log (G.vertices.length+1))^k
  have pos : 0 ≤ B := by
    have lg : 0 ≤ Real.log (G.vertices.length + 1) := Real.log_nonneg (by simp)
    unfold B
    positivity
  have per (l : Face G) : Integrable (t l) μ ∧ (∫ ω, t l ω ∂μ) ≤ B := by
    obtain ⟨int,cost⟩ := (time (domain h l) a true).2.2 (meas l)
    rw [vertex_count] at cost
    have ic : Integrable (fun _ : Ω => (localWork l : ℝ)) μ := integrable_const _
    refine ⟨int.add ic,?_⟩
    unfold t fixed call
    rw [integral_add int ic,integral_const,probReal_univ,one_smul]
    have w : (localWork l : ℝ) ≤ 230*(G.vertices.length : ℝ) := by
      exact_mod_cast local_bound l h
    refine (add_le_add cost (w.trans (scale _ n k))).trans_eq ?_
    unfold B D
    ring
  obtain ⟨int,charge⟩ := trial_integral (visits G) t (fun l _ => (per l).1)
  refine ⟨int,charge.trans_le ((total h _ pos (fun l => (per l).2)).trans_eq ?_)⟩
  unfold B
  ring

end ConvexOrthogonal.Plane.Outer.Batch
