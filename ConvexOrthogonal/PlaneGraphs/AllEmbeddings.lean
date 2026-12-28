import ConvexOrthogonal.PlaneGraphs.Triconnected
import ConvexOrthogonal.PlaneGraphs.OuterComplexity

/-!
# §3.4, co:14. Solver scan over all planar embeddings

In the triconnected case, the identical scan and the identical call
durations cover all embeddings with this incidence relation. The
external topological facts are isolated in External.Whitney.
-/
namespace ConvexOrthogonal.Plane.Outer
open MeasureTheory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Incidence
variable {V E : Type} [Fintype V] [DecidableEq E] {G : Plane E}
  {B : Incidence V E} {planar : (V → List V) → Prop}

def Best (B : Incidence V E) (G : Plane E) (solve : Solver E) :=
  Answers (fun x : Plane E × Shape E => B.Embedding x.1 ∧ x.1.Convex x.2)
    (fun x => (x.1.cost x.2 : Int)) (exportChoice G solve)

theorem Rows.export_answer (R : B.Rows G) (tri : B.Triconnected)
    (w : External.Whitney B planar) (del : External.DeleteCopies B planar)
    (faces : External.FaceBoundaries B) {solve : Solver E}
    (answer : Answers (Valid G true) (score G) (choose G solve)) : B.Best G solve := by
  have cov := (R.unique_rotations tri w del faces).coverage R.part R.rot R.nonempty
  unfold Best exportChoice
  generalize choose G solve = z at answer ⊢
  cases answer with
  | none absent =>
    apply Answers.none
    rintro ⟨H,s⟩ ⟨hh,hv⟩
    obtain ⟨l,hl,r,hm⟩ := cov.covers H hh
    exact absent (l,r.pull s) ⟨hl,hm.convex hv⟩
  | some x hx least =>
    apply Answers.some
    · exact ⟨cov.sound x.1 hx.1,hx.2⟩
    · rintro ⟨H,s⟩ ⟨hh,hv⟩
      obtain ⟨l,hl,r,hm⟩ := cov.covers H hh
      change (G.cost x.2 : Int) ≤ (H.cost s : Int)
      rw [← hm.cost s]
      exact least (l,r.pull s) ⟨hl,hm.convex hv⟩

end Incidence

theorem co_14_triconnected_deterministic (S : External.Solver) (K : External.Rounder)
    (hs : External.VanDenBrand S) (hk : External.KangPayor K)
    (passes : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E : Type} [Fintype V] [DecidableEq E] {G : Plane E}
      {B : Incidence V E} {planar : (V → List V) → Prop},
      B.Rows G → B.Triconnected → External.Whitney B planar → External.DeleteCopies B planar →
      External.FaceBoundaries B →
      ∃ p : Preparation E, Prepared G p ∧ B.Best G (invoke p S K) ∧
      ((G.outer :: G.inner).map (fun l => duration p S K passes (G.trial l))).sum ≤
        C * (G.vertices.length : ℝ)^(2+ε) := by
  obtain ⟨C,hC,run⟩ := co_14_calls_deterministic S K hs hk passes ε he
  refine ⟨C,hC,?_⟩
  intro V E _ _ G B planar R tri w del faces
  have src := R.source tri faces
  obtain ⟨p,hp⟩ := src.prepared
  obtain ⟨answer,time⟩ := run p src hp
  exact ⟨p,hp,R.export_answer tri w del faces answer,time⟩

theorem co_14_triconnected_randomized {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Ω → External.Solver) (K : External.Rounder)
    (hs : External.Dong μ S) (ht : External.DongTime μ S) (hk : External.KangPayor K)
    (passes : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {V E : Type} [Fintype V] [DecidableEq E] {G : Plane E}
      {B : Incidence V E} {planar : (V → List V) → Prop},
      B.Rows G → B.Triconnected → External.Whitney B planar → External.DeleteCopies B planar →
      External.FaceBoundaries B →
      ∃ p : Preparation E, Prepared G p ∧ (∀ᵐ ω ∂μ, B.Best G (invoke p (S ω) K)) ∧
      ((∀ l ∈ G.outer :: G.inner,
          AEStronglyMeasurable (fun ω => duration p (S ω) K passes (G.trial l)) μ) →
        (∫ ω, ((G.outer :: G.inner).map (fun l => duration p (S ω) K passes (G.trial l))).sum ∂μ) ≤
          C * (G.vertices.length : ℝ)^2 * (Real.log (G.vertices.length + 1))^k) := by
  obtain ⟨C,k,hC,run⟩ := co_14_calls_randomized S K hs ht hk passes
  refine ⟨C,k,hC,?_⟩
  intro V E _ _ G B planar R tri w del faces
  have src := R.source tri faces
  obtain ⟨p,hp⟩ := src.prepared
  obtain ⟨answer,time⟩ := run p src hp
  refine ⟨p,hp,?_,time⟩
  filter_upwards [answer] with ω ans
  exact R.export_answer tri w del faces ans

end ConvexOrthogonal.Plane.Outer
