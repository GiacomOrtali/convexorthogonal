import ConvexOrthogonal.PlaneGraphs.Invocation
import ConvexOrthogonal.PlaneGraphs.TotalTime

/-!
# Uniform running-time bounds for `th:1` (§3.4)

The parameter passes is a fixed number of charged scans of the explicit
record lists in Operations. The constants are uniform in the graph and
the choice of its indices and spanning tree. The arithmetic costs of the
three external routines use their respective interfaces. The separate
theorem `th_1_invocation` gives the decision and optimum for each exact
answer returned by the solver and rounder.
-/
namespace ConvexOrthogonal.Plane
open External MeasureTheory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def DeterministicCost {E : Type} [DecidableEq E] (G : Plane E) (P : Request)
    (passes : ℕ) (S : Solver) (K : Rounder) (C ε : ℝ) :=
  P.Exact (S.output P) ∧
    P.total S K (G.work P passes) ≤ C * (G.vertices.length : ℝ)^(1+ε)

def ExpectedCost {E : Type} [DecidableEq E] (G : Plane E) (P : Request)
    (passes : ℕ) (S : Ω → Solver) (K : Rounder) (μ : Measure Ω) (C : ℝ) (k : ℕ) :=
  (∀ᵐ ω ∂μ, P.Exact ((S ω).output P)) ∧
    (AEStronglyMeasurable (fun ω => P.total (S ω) K (G.work P passes)) μ →
      Integrable (fun ω => P.total (S ω) K (G.work P passes)) μ ∧
      (∫ ω, P.total (S ω) K (G.work P passes) ∂μ) ≤
        C * G.vertices.length * (Real.log (G.vertices.length + 1))^k)

theorem deterministic_scans (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (passes : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E} (P : Request),
      G.Partitions → (∀ l ∈ G.vertices, l.length ≤ 4) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
      P.Input → P.Size G.vertices.length → G.DeterministicCost P passes S K C ε := by
  obtain ⟨C,hC,time⟩ := Request.deterministic_total S K hs hk (passes*8192) ε he
  refine ⟨C,hC,?_⟩
  intro E _ G P part deg euler input size
  exact ⟨hs.1 P input,time _ _ _ input size (work_bound part deg euler P size passes)⟩

theorem randomized_scans (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) (passes : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E} (P : Request),
      G.Partitions → (∀ l ∈ G.vertices, l.length ≤ 4) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
      P.Input → P.net.Spherical → P.Size G.vertices.length →
        G.ExpectedCost P passes S K μ C k := by
  obtain ⟨C,k,hC,time⟩ := Request.randomized_total S K hs ht hk (passes*8192)
  refine ⟨C,k,hC,?_⟩
  intro E _ G P part deg euler input plane size
  exact ⟨hs P input plane,time _ _ _ input plane size (work_bound part deg euler P size passes)⟩

theorem th_1_deterministic (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (passes : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (I : G.subdivision.Indices) (T : I.net.Spanning G.treeRoot),
      G.Partitions → G.FollowsRotation → G.DartConnected → (∀ q ∈ G.faces, q.2 ≠ []) →
      (∀ l ∈ G.vertices, 2 ≤ l.length) → (∀ l ∈ G.vertices, l.length ≤ 4) →
      (∀ e ∈ G.edges, (e,false) ∉ G.outer) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
        G.DeterministicCost (job I T) passes S K C ε := by
  obtain ⟨C,hC,time⟩ := deterministic_scans S K hs hk passes ε he
  refine ⟨C,hC,?_⟩
  intro E _ G I T part rot conn faces_ne degree deg orient euler
  obtain ⟨input,_,size⟩ := job_spec I T part rot conn faces_ne degree deg orient euler
  exact time _ part deg euler input size

theorem th_1_randomized (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) (passes : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (I : G.subdivision.Indices) (T : I.net.Spanning G.treeRoot),
      G.Partitions → G.FollowsRotation → G.DartConnected → (∀ q ∈ G.faces, q.2 ≠ []) →
      (∀ l ∈ G.vertices, 2 ≤ l.length) → (∀ l ∈ G.vertices, l.length ≤ 4) →
      (∀ e ∈ G.edges, (e,false) ∉ G.outer) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
        G.ExpectedCost (job I T) passes S K μ C k := by
  obtain ⟨C,k,hC,time⟩ := randomized_scans S K hs ht hk passes
  refine ⟨C,k,hC,?_⟩
  intro E _ G I T part rot conn faces_ne degree deg orient euler
  obtain ⟨input,plane,size⟩ := job_spec I T part rot conn faces_ne degree deg orient euler
  exact time _ part deg euler input plane size

end ConvexOrthogonal.Plane
