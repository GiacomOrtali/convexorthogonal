import ConvexOrthogonal.PlaneGraphs.SolverAdapter

/-! §§3.4 and 6. The actual generated integer files, the
circulation vector and both algorithms on the same invocation.
The graph is given by the two partitions with original edge IDs. -/
namespace ConvexOrthogonal.Plane.Report
open Flow Network External MeasureTheory
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E : Type} [DecidableEq E] {G : Plane E}
    (d : Domain G) (a : G.Numbers) (outer : Bool)

def Generated :=
  let c := run d a outer
  let x := adapter d a outer
  Delivered c.P x.input x.rounder x.transfer ∧ c.P.Input ∧ c.P.net.Spherical ∧
  ∀ (S : Solver) (K : Rounder), KangPayor K → c.P.Exact (S.output c.P) →
    Correct G outer (c.value S K)
      (x.decode (K.output c.P.closed (c.P.extend (S.output c.P)))) ∧
    overhead d a + c.work S K ≤ 33540 * G.vertices.length

theorem generated : Generated d a outer := by
  have v := computed d a outer
  have m := adapter_matches d a outer
  refine ⟨?_,v.input,v.plane,?_⟩
  · rw [m.input,m.rounder,m.transfer]
    exact v.files
  intro S K hk ok
  rw [m.output]
  exact ⟨v.correct _ _ hk ok,linear d a outer S K⟩

theorem th_fixed_files (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (d : Domain G) (a : G.Numbers) (outer : Bool),
      let c := run d a outer
      Generated d a outer ∧ c.Optimal G outer S K ∧
        c.elapsed (overhead d a) S K ≤ C * (G.vertices.length : ℝ)^(1+ε) := by
  obtain ⟨C,p,t⟩ := Call.deterministic S K hs hk 2786 ε he
  exact ⟨C,p,fun d a o => ⟨generated d a o,t _ (computed d a o) (overhead_bound d a)⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem th_fixed_files_expected (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (d : Domain G) (a : G.Numbers) (outer : Bool),
      Generated d a outer ∧ (run d a outer).Expected G outer (overhead d a) S K μ C k := by
  obtain ⟨C,k,p,t⟩ := Call.randomized S K hs ht hk 2786
  exact ⟨C,k,p,fun d a o => ⟨generated d a o,t _ (computed d a o) (overhead_bound d a)⟩⟩

end ConvexOrthogonal.Plane.Report
