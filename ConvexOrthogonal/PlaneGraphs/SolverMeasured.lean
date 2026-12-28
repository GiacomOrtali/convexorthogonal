import ConvexOrthogonal.PlaneGraphs.SolverAssembly

/-! §§3.4 and 6. Uniform time bounds with the measured work of
the actual call. The extra charge is for initial input indexing.
The expected-time proof uses measurability of the total time only. -/
namespace ConvexOrthogonal.Plane.Report.Call
open External MeasureTheory
variable {E : Type} [DecidableEq E] {G : Plane E}
    {outer : Bool} {c : Call E}

def elapsed (c : Call E) (index : ℕ) (S : Solver) (K : Rounder) :=
  c.P.total S K (index + c.work S K)

def Optimal (c : Call E) (G : Plane E) (outer : Bool) (S : Solver) (K : Rounder) :=
  Correct G outer (c.value S K) (c.answer S K).2

theorem Verified.same (h : c.Verified G outer) (S T : Solver) (K : Rounder)
    (hk : KangPayor K) (s : c.P.Exact (S.output c.P)) (t : c.P.Exact (T.output c.P)) :
    c.work S K = c.work T K := by
  rw [work,work,h.charge,h.charge]
  exact congrArg (c.prep + ·) ((h.correct S K hk s).same_bill (h.correct T K hk t))

theorem deterministic (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (A : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      {outer : Bool} {c : Call E} (index : ℕ),
      c.Verified G outer → index ≤ A * G.vertices.length →
        c.Optimal G outer S K ∧ c.elapsed index S K ≤ C * (G.vertices.length : ℝ)^(1+ε) := by
  obtain ⟨C,pos,t⟩ := Request.deterministic_total S K hs hk (A+30754) ε he
  refine ⟨C,pos,?_⟩
  intro E _ G o c i h le
  exact ⟨h.correct _ _ hk (hs.1 _ h.input),t _ _ _ h.input h.size
    (by rw [Nat.add_mul]; exact Nat.add_le_add le (h.linear S K))⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Expected (c : Call E) (G : Plane E) (outer : Bool) (i : ℕ) (S : Ω → Solver)
    (K : Rounder) (μ : Measure Ω) (C : ℝ) (k : ℕ) :=
  (∀ᵐ ω ∂μ, c.Optimal G outer (S ω) K) ∧
  (AEStronglyMeasurable (fun ω => c.elapsed i (S ω) K) μ →
    Integrable (fun ω => c.elapsed i (S ω) K) μ ∧
    (∫ ω, c.elapsed i (S ω) K ∂μ) ≤ C*G.vertices.length*(Real.log (G.vertices.length+1))^k)

theorem randomized (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) (A : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      {outer : Bool} {c : Call E} (index : ℕ),
      c.Verified G outer → index ≤ A * G.vertices.length →
        c.Expected G outer index S K μ C k := by
  obtain ⟨C,k,pos,t⟩ := Request.randomized_total S K hs ht hk (A+30754)
  refine ⟨C,k,pos,?_⟩
  intro E _ G o c i h le
  have ok := hs _ h.input h.plane
  refine ⟨ok.mono (fun ω a => h.correct (S ω) K hk a),?_⟩
  intro meas
  obtain ⟨j,hj⟩ := ok.exists
  let w := i + c.work (S j) K
  have bound : w ≤ (A+30754)*G.vertices.length := by
    rw [Nat.add_mul]
    exact Nat.add_le_add le (h.linear _ _)
  have eq : (fun ω => c.elapsed i (S ω) K) =ᵐ[μ] (fun ω => c.P.total (S ω) K w) := by
    filter_upwards [ok] with ω ho
    simp only [elapsed,h.same (S ω) (S j) K hk ho hj,w]
  obtain ⟨int,cost⟩ := t c.P _ w h.input h.plane h.size bound (meas.congr eq)
  exact ⟨int.congr eq.symm,(integral_congr_ae eq).trans_le cost⟩

end ConvexOrthogonal.Plane.Report.Call
