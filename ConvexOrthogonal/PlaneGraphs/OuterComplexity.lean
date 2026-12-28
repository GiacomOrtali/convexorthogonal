import ConvexOrthogonal.PlaneGraphs.OuterCalls
import ConvexOrthogonal.PlaneGraphs.OuterTime

/-!
# Uniform time and correctness over all outer walks (`co:14`)

All trials can share randomness. Almost-sure correctness follows by
finite intersection. The running times add by linearity of expectation.
The same fixed scan budget is used for preparation, decoding, comparison
and copying a winning witness in each trial.
-/
namespace ConvexOrthogonal.Plane.Outer
open MeasureTheory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem co_14_calls_deterministic (S : External.Solver) (K : External.Rounder)
    (hs : External.VanDenBrand S) (hk : External.KangPayor K)
    (passes : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E} (p : Preparation E),
      Source G → Prepared G p →
      Answers (Valid G true) (score G) (choose G (invoke p S K)) ∧
      ((G.outer :: G.inner).map (fun l => duration p S K passes (G.trial l))).sum ≤
        C * (G.vertices.length : ℝ)^(2+ε) := by
  obtain ⟨C,hC,time⟩ := th_1_deterministic S K hs hk passes ε he
  refine ⟨3*C,by positivity,?_⟩
  intro E _ G p h hp
  have pos := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  constructor
  · exact co_14_calls p S K h hp hk
      (fun l hl U _ => hs.1 _ (U.valid (h.ready hl)).1)
  · apply co_14_deterministic h.part h.upper h.euler pos _ hC
    intro l hl
    obtain ⟨U,hu⟩ := hp l hl
    have r := h.ready hl
    have t := (time U.I U.T r.part r.rot r.conn r.nonempty r.degree r.upper r.orient r.euler).2
    rw [trial_length] at t
    simp only [duration,hu]
    exact t

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem almost_all_trials {B : Type} (ls : List B) (ok : B → Ω → Prop)
    (each : ∀ l ∈ ls, ∀ᵐ ω ∂μ, ok l ω) : ∀ᵐ ω ∂μ, ∀ l ∈ ls, ok l ω := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    filter_upwards [each l List.mem_cons_self,ih (fun x hx => each x (by simp [hx]))]
      with ω h t
    simpa using And.intro h t

variable [IsProbabilityMeasure μ]

theorem co_14_calls_randomized (S : Ω → External.Solver) (K : External.Rounder)
    (hs : External.Dong μ S) (ht : External.DongTime μ S) (hk : External.KangPayor K)
    (passes : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (p : Preparation E), Source G → Prepared G p →
      (∀ᵐ ω ∂μ, Answers (Valid G true) (score G) (choose G (invoke p (S ω) K))) ∧
      ((∀ l ∈ G.outer :: G.inner,
          AEStronglyMeasurable (fun ω => duration p (S ω) K passes (G.trial l)) μ) →
        (∫ ω, ((G.outer :: G.inner).map (fun l => duration p (S ω) K passes (G.trial l))).sum ∂μ) ≤
          C * (G.vertices.length : ℝ)^2 * (Real.log (G.vertices.length + 1))^k) := by
  obtain ⟨C,k,hC,time⟩ := th_1_randomized S K hs ht hk passes
  refine ⟨3*C,k,by positivity,?_⟩
  intro E _ G p h hp
  have pos := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  constructor
  · let ok := fun l ω => ∀ U, p (G.trial l) = some U → U.call.Exact ((S ω).output U.call)
    have each (l) (hl : l ∈ G.outer :: G.inner) : ∀ᵐ ω ∂μ, ok l ω := by
      obtain ⟨U,hu⟩ := hp l hl
      obtain ⟨hp',plane,_⟩ := U.valid (h.ready hl)
      filter_upwards [hs _ hp' plane] with ω exact
      intro V hv
      have eq := Option.some.inj (hv.symm.trans hu)
      subst V
      exact exact
    filter_upwards [almost_all_trials _ ok each] with ω complete
    exact co_14_calls p _ K h hp hk complete
  · intro measurable
    let t := fun l ω => duration p (S ω) K passes (G.trial l)
    have per (l) (hl : l ∈ G.outer :: G.inner) :
        Integrable (t l) μ ∧ (∫ ω, t l ω ∂μ) ≤
          C * G.vertices.length * (Real.log (G.vertices.length + 1))^k := by
      obtain ⟨U,hu⟩ := hp l hl
      have r := h.ready hl
      have bound := (time U.I U.T r.part r.rot r.conn r.nonempty r.degree r.upper
        r.orient r.euler).2
      have hm := measurable l hl
      simp only [t,duration,hu] at hm ⊢
      rw [trial_length] at bound
      exact bound hm
    exact co_14_randomized h.part h.upper h.euler pos t hC k (fun l hl => (per l hl).1)
      (fun l hl => (per l hl).2)

end ConvexOrthogonal.Plane.Outer
