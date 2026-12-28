module
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace ConvexOrthogonal.External
abbrev Point := ℝ × ℝ

/-- Every horizontal or vertical section is an interval, possibly empty. -/
def OrthogonallyConvex (P : Set Point) : Prop :=
  ∀ a b c d : ℝ, a ≤ b → b ≤ c →
    ((a,d) ∈ P → (c,d) ∈ P → (b,d) ∈ P) ∧
    ((d,a) ∈ P → (d,c) ∈ P → (d,b) ∈ P)

end ConvexOrthogonal.External
