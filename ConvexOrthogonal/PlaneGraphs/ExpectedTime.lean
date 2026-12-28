module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Ring

/-! §3.4. Aggregation of integrable running times over a list. -/
@[expose] public section
namespace ConvexOrthogonal.Plane.Outer
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Linearity of expectation for the actual list of trials, with
multiplicities. This also applies to relabelled copies of the same walk. -/
theorem trial_integral {A : Type} (ls : List A) (t : A → Ω → ℝ)
    (hi : ∀ l ∈ ls, Integrable (t l) μ) :
    Integrable (fun ω => (ls.map (fun l => t l ω)).sum) μ ∧
    (∫ ω, (ls.map (fun l => t l ω)).sum ∂μ) = (ls.map (fun l => ∫ ω, t l ω ∂μ)).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨intTail,eqTail⟩ := ih (fun x hx => hi x (by simp [hx]))
    have intHead := hi l (by simp)
    simp only [List.map_cons,List.sum_cons]
    exact ⟨intHead.add intTail, (integral_add intHead intTail).trans (congrArg _ eqTail)⟩

end ConvexOrthogonal.Plane.Outer
