import ConvexOrthogonal.PlaneGraphs.SolverMeasured
import ConvexOrthogonal.PlaneGraphs.IndexBudget

/-! §§3.4 and 6. End-to-end bounds in the indexed record model.
The Boolean selects whether the outer face is tested. Edge numbers
are part of the representation of the input, as in IndexNumbers. -/
namespace ConvexOrthogonal.Plane.Report
open External MeasureTheory
variable {E : Type} [DecidableEq E] {G : Plane E}
    (d : Domain G) (a : G.Numbers)

omit [DecidableEq E] in
theorem Domain.outer (d : Domain G) : G.outer ≠ [] :=
  d.faces (.O,G.outer) (by simp [Plane.faces])

def indices := scanIndex d.part d.outer a
def indexing := scanWork d.part d.outer a

noncomputable def run (outer : Bool) : Call E := issue d (indices d a) outer

theorem computed (outer : Bool) : (run d a outer).Verified G outer :=
  issued _ _ _

theorem indexed (outer : Bool) (S : Solver) (K : Rounder) :
    indexing d a + (run d a outer).work S K ≤ 33210*G.vertices.length := by
  have x : indexing d a ≤ 2456*G.vertices.length :=
    scan_work a d.part d.outer d.deg d.euler
  have y := (computed d a outer).linear S K
  omega

theorem th_fixed_deterministic (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (d : Domain G) (a : G.Numbers) (outer : Bool),
      let c := run d a outer
      c.Optimal G outer S K ∧
        c.elapsed (indexing d a) S K ≤ C * (G.vertices.length : ℝ)^(1+ε) := by
  obtain ⟨C,p,t⟩ := Call.deterministic S K hs hk 2456 ε he
  exact ⟨C,p,fun d a o => t _ (computed d a o) (scan_work a d.part d.outer d.deg d.euler)⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem th_fixed_randomized (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (d : Domain G) (a : G.Numbers) (outer : Bool),
      (run d a outer).Expected G outer (indexing d a) S K μ C k := by
  obtain ⟨C,k,p,t⟩ := Call.randomized S K hs ht hk 2456
  exact ⟨C,k,p,fun d a o => t _ (computed d a o) (scan_work a d.part d.outer d.deg d.euler)⟩

end ConvexOrthogonal.Plane.Report
