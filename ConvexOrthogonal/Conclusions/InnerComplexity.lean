import ConvexOrthogonal.Conclusions.InnerInvocation
import ConvexOrthogonal.PlaneGraphs.Complexity

/-!
# Time bounds for the contracted input (§6, `th:internal-faces-fixed`)

Use the same charged scans and the same external algorithms as §3.4.
The planar certificate and the size bounds here refer to the contracted
network with its own spanning tree.
-/
namespace ConvexOrthogonal.Plane
open External MeasureTheory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem th_internal_deterministic (S : Solver) (K : Rounder) (hs : VanDenBrand S)
    (hk : KangPayor K) (passes : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (I : G.subdivision.Indices) (T : I.innerNet.Spanning (innerRoot I)),
      G.Partitions → G.FollowsRotation → G.DartConnected → (∀ q ∈ G.faces, q.2 ≠ []) →
      (∀ l ∈ G.vertices, 2 ≤ l.length) → (∀ l ∈ G.vertices, l.length ≤ 4) →
      (∀ e ∈ G.edges, (e,false) ∉ G.outer) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
        G.DeterministicCost (innerJob I T) passes S K C ε := by
  obtain ⟨C,hC,time⟩ := deterministic_scans S K hs hk passes ε he
  refine ⟨C,hC,?_⟩
  intro E _ G I T part rot conn faces_ne degree deg orient euler
  obtain ⟨input,_,size⟩ := inner_job_spec I T part rot conn faces_ne degree deg orient euler
  exact time _ part deg euler input size

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem th_internal_randomized (S : Ω → Solver) (K : Rounder) (hs : Dong μ S)
    (ht : DongTime μ S) (hk : KangPayor K) (passes : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {E : Type} [DecidableEq E] {G : Plane E}
      (I : G.subdivision.Indices) (T : I.innerNet.Spanning (innerRoot I)),
      G.Partitions → G.FollowsRotation → G.DartConnected → (∀ q ∈ G.faces, q.2 ≠ []) →
      (∀ l ∈ G.vertices, 2 ≤ l.length) → (∀ l ∈ G.vertices, l.length ≤ 4) →
      (∀ e ∈ G.edges, (e,false) ∉ G.outer) →
      G.vertices.length + G.inner.length = G.edges.length + 1 →
        G.ExpectedCost (innerJob I T) passes S K μ C k := by
  obtain ⟨C,k,hC,time⟩ := randomized_scans S K hs ht hk passes
  refine ⟨C,k,hC,?_⟩
  intro E _ G I T part rot conn faces_ne degree deg orient euler
  obtain ⟨input,plane,size⟩ := inner_job_spec I T part rot conn faces_ne degree deg orient euler
  exact time _ part deg euler input plane size

end ConvexOrthogonal.Plane
