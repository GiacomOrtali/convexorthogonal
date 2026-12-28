import ConvexOrthogonal.PlaneGraphs.AllTrialsTime

/-! §3.4 co:14, triconnected case. The finite answer supplies the
chosen face of the original rotation system and a tape in the original
edge order. Compare its price to every embedding of the incidence graph.
-/
namespace ConvexOrthogonal.Plane.Outer.Batch
open Report MeasureTheory
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E V : Type} [DecidableEq E] [Fintype V] {G : Plane E}
    {B : Incidence V E} {planar : (V → List V) → Prop}

def Best (B : Incidence V E) (G : Plane E) (x : Option (Ticket E)) :=
  (x = none ∧ ¬∃ (H : Plane E) (s : Shape E), B.Embedding H ∧ H.Convex s) ∨
    ∃ (l : List (Dart E)) (s : Shape E),
      x = some (l,describe G s) ∧ B.Embedding (G.atFace l) ∧ (G.atFace l).Convex s ∧
        ∀ H, B.Embedding H → ∀ u, H.Convex u → G.cost s ≤ H.cost u

theorem Won.best {x : Option (Ticket E)} (opt : Won G x)
    (R : B.Rows G) (tri : B.Triconnected)
    (w : External.Whitney B planar) (del : External.DeleteCopies B planar)
    (faces : External.FaceBoundaries B) : Best B G x := by
  have cov := (R.unique_rotations tri w del faces).coverage R.part R.rot R.nonempty
  rcases opt with ⟨eq,no⟩ | ⟨l,s,eq,h,least⟩
  · refine .inl ⟨eq,?_⟩
    rintro ⟨H,s,hh,hv⟩
    obtain ⟨l,hl,r,hm⟩ := cov.covers H hh
    exact no ⟨(l,r.pull s),hl,hm.convex hv⟩
  refine .inr ⟨l,s,eq,cov.sound l h.1,h.2,?_⟩
  intro H hh u hu
  obtain ⟨t,ht,r,hm⟩ := cov.covers H hh
  rw [← hm.cost u]
  exact least (t,r.pull u) ⟨ht,hm.convex hu⟩

theorem co_14_all_files (S : External.Solver) (K : External.Rounder)
    (hs : External.VanDenBrand S) (hk : External.KangPayor K) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E : Type} [Fintype V] [DecidableEq E] {G : Plane E}
      {B : Incidence V E} {planar : (V → List V) → Prop}
      (R : B.Rows G) (tri : B.Triconnected)
      (_ : External.Whitney B planar) (_ : External.DeleteCopies B planar)
      (faces : External.FaceBoundaries B) (a : G.Numbers),
      let h := R.source tri faces
      Certified h a S K ∧ Best B G (solve h a S K).2 ∧
        elapsed h a S K ≤ C * (G.vertices.length : ℝ)^(2+ε) := by
  obtain ⟨C,p,time⟩ := co_14_files S K hs hk ε he
  refine ⟨C,p,?_⟩
  intro V E _ _ G B planar R tri w del faces a
  obtain ⟨cert,t⟩ := time (R.source tri faces) a
  exact ⟨cert,cert.optimum.best R tri w del faces,t⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem co_14_all_files_expected (S : Ω → External.Solver) (K : External.Rounder)
    (hs : External.Dong μ S) (ht : External.DongTime μ S) (hk : External.KangPayor K) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {V E : Type} [Fintype V] [DecidableEq E] {G : Plane E}
      {B : Incidence V E} {planar : (V → List V) → Prop}
      (R : B.Rows G) (tri : B.Triconnected)
      (_ : External.Whitney B planar) (_ : External.DeleteCopies B planar)
      (faces : External.FaceBoundaries B) (a : G.Numbers),
      let h := R.source tri faces
      (∀ᵐ ω ∂μ, Certified h a (S ω) K ∧ Best B G (solve h a (S ω) K).2) ∧
       (Measured h a S K μ →
        Integrable (fun ω => elapsed h a (S ω) K) μ ∧
        (∫ ω, elapsed h a (S ω) K ∂μ) ≤
          C * (G.vertices.length : ℝ)^2 * (Real.log (G.vertices.length+1))^k) := by
  obtain ⟨C,k,p,time⟩ := co_14_files_expected S K hs ht hk
  refine ⟨C,k,p,?_⟩
  intro V E _ _ G B planar R tri w del faces a
  obtain ⟨cert,t⟩ := time (R.source tri faces) a
  exact ⟨cert.mono fun _ c => ⟨c,c.optimum.best R tri w del faces⟩,t⟩

end ConvexOrthogonal.Plane.Outer.Batch
