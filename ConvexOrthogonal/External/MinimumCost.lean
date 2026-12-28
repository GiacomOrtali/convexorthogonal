import ConvexOrthogonal.PlaneGraphs.SolverInput
import ConvexOrthogonal.PlaneGraphs.ExpectedTime

/-!
# External algorithm interfaces (§3.4, §6)

The three predicates below are hypotheses about algorithms, including
their costs. No axiom supplies an implementation. The restrictions to
feasible simple inputs, to a linear bound on the integral data and to
at most twice as many arcs as nodes suffice for our applications.

* `vdbrand`, van den Brand et al., FOCS 2023, Theorem 1.1,
  DOI 10.1109/FOCS57990.2023.00037, https://arxiv.org/abs/2309.16629.
  Specialize the bound m^(1+o(1)) log U log C to polynomial data.
  The same solver must satisfy the estimate for every positive ε.
* `dong`, Dong et al., SODA 2022, Theorem 1,
  DOI 10.1137/1.9781611977073.7, https://arxiv.org/abs/2205.01562.
  For a planar input, the expected bound is Õ(n log M), here with
  M ≤ 96n+4. The demand convention is the negative of our supply.
* `rounding`, Kang and Payor, Flow Rounding, §§3.2 and 4,
  https://arxiv.org/abs/1507.08139. Use costed circulation rounding,
  with the weaker O(m log(n+1)) bound. No randomization is needed.

The running times are operation counts in the algorithms' respective
models. There is no claim here about implementing arbitrary real
arithmetic by single-word machine operations.
-/
namespace ConvexOrthogonal.External
open Flow MeasureTheory

structure Request where
  V : Type
  A : Type
  [finiteV : Fintype V]
  [finiteA : Fintype A]
  [eqV : DecidableEq V]
  net : Network V A
  cap : A → ℤ
  supply : V → ℤ

attribute [instance] Request.finiteV Request.finiteA Request.eqV

namespace Request
variable (P : Request)
def n := Fintype.card P.V
def m := Fintype.card P.A

def Input :=
  0 < P.n ∧ P.n ≤ P.m ∧ P.m ≤ 2 * P.n ∧ P.net.Simple ∧
  P.net.SmallData P.cap P.supply (48*P.m+4) ∧ ∃ r, P.net.RealFeasible P.cap P.supply r

def Exact (r : P.A → ℝ) := P.net.RealOptimal P.cap P.supply r

def Circle (r : P.A → ℝ) :=
  P.net.Simple ∧ (∀ a, 0 ≤ r a ∧ r a ≤ (P.cap a : ℝ)) ∧ ∀ x, P.net.div r x = 0

def Rounded (r : P.A → ℝ) (g : P.A → ℤ) :=
  (∀ x, P.net.div g x = 0) ∧ Network.Rounded r g ∧ P.net.value (lift g) ≤ P.net.value r

end Request

structure Solver where
  output : (P : Request) → P.A → ℝ
  steps : Request → ℕ

structure Rounder where
  output : (P : Request) → (P.A → ℝ) → P.A → ℤ
  steps : (P : Request) → (P.A → ℝ) → ℕ

def VanDenBrand (S : Solver) :=
  (∀ P : Request, P.Input → P.Exact (S.output P)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Request, P.Input → (S.steps P : ℝ) ≤ C * (P.m : ℝ) ^ (1+ε)

def Dong {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Solver) :=
  ∀ P : Request, P.Input → P.net.Spherical → ∀ᵐ ω ∂μ, P.Exact ((S ω).output P)

def DongTime {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Solver) :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ P : Request, P.Input → P.net.Spherical →
    Integrable (fun ω => ((S ω).steps P : ℝ)) μ ∧
    (∫ ω, ((S ω).steps P : ℝ) ∂μ) ≤ C * (P.n : ℝ) * (Real.log (P.n + 1))^k

def KangPayor (K : Rounder) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Request) r, P.Circle r →
    P.Rounded r (K.output P r) ∧ (K.steps P r : ℝ) ≤ C * P.m * Real.log (P.n + 1)

end ConvexOrthogonal.External
