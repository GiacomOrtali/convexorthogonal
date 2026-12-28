import ConvexOrthogonal.PlaneGraphs.Correctness
import ConvexOrthogonal.External.Polygon

/-! §§2,3,6. External interface for a fixed biconnected plane embedding.
No new axiom. Both cited characterizations are explicit premises.

* ref2, R. Tamassia, SIAM J. Comput. 16 (1987), DOI 10.1137/0216030.
* Sack (1984), Remark 3.1, Corollary 3.3, Theorem 3.2 and ref5,
  Chang and Yen (2017), DOI 10.1016/j.comgeo.2017.01.003.

The drawing type is a parameter. A concrete interpretation must take
exactly the orthogonal planar drawings respecting the chosen embedding,
with Records the sector and bend data and region the closed polygon
(including for the outside). The interface does not construct drawings. -/
namespace ConvexOrthogonal.External
open Letter
variable {E D : Type} (G : Plane E)
structure Geometry (E D : Type) where
  records : D → Shape E → Prop
  region : D → List (Dart E) → Set Point

variable (M : Geometry E D)

/-- le:tamassia. No convexity, cost or flow claim occurs here. -/
def Tamassia : Prop :=
  ∀ s, (∃ d, M.records d s) ↔
    (∀ l ∈ G.vertices, SectorSum l s.sector) ∧
    (∀ q ∈ G.faces, rot (s.boundary q.2) = q.1.signed 4)

/-- le:convex. The critical letter in the exterior walk is T because
the enclosed polygon sees the complementary angle. -/
def PolygonCriterion : Prop :=
  ∀ d s, M.records d s → ∀ q ∈ G.faces,
    OrthogonallyConvex (M.region d q.2) ↔ CyclicNoPair q.1.critical (s.boundary q.2)

/-- de:2 with full or internal convexity. -/
def Representation (s : Shape E) (outerTest : Bool := true) : Prop :=
  ∃ d, M.records d s ∧ ∀ q ∈ G.faces, q.1.tested outerTest = true →
    OrthogonallyConvex (M.region d q.2)

variable {G M}
theorem criteria (ht : Tamassia G M) (hc : PolygonCriterion G M)
    (s : Shape E) (mode : Bool) : Representation G M s mode ↔ G.Convex s mode := by
  constructor
  · rintro ⟨d,h,faces⟩
    obtain ⟨hv,hr⟩ := (ht s).mp ⟨d,h⟩
    refine ⟨hv,fun q hq => ⟨hr q hq,?_⟩⟩
    split
    · next eq => exact (hc d s h q hq).mp (faces q hq eq)
    · trivial
  · rintro ⟨hv,hf⟩
    obtain ⟨d,h⟩ := (ht s).mpr ⟨hv,fun q hq => (hf q hq).1⟩
    refine ⟨d,h,fun q hq eq => (hc d s h q hq).mpr ?_⟩
    simpa only [eq, ite_true] using (hf q hq).2

variable [DecidableEq E]

/-- le:10, conditional only on the two external characterizations and
incidence data, with minimization over all realizable shapes. -/
theorem le_10 (hi : G.Incidences) (ht : Tamassia G M) (hc : PolygonCriterion G M)
    (h : ∃ s, Representation G M s) :
    ∃ v, Representation G M v ∧ (∀ s, Representation G M s → G.cost v ≤ G.cost s) ∧
      (∀ e ∈ G.edges, Normalization.Uniform (v.bends e)) ∧ G.Fits v := by
  simp only [criteria ht hc] at h ⊢
  exact Normalization.le_10 hi h

theorem le_12 (hi : G.Incidences) (ht : Tamassia G M) (hc : PolygonCriterion G M) :
    (∀ f, G.subdivision.Feasible f →
      Representation G M (G.decode f) ∧ (G.cost (G.decode f) : Int) ≤ G.subdivision.cost f) ∧
    (∀ s, Representation G M s → G.Fits s →
      G.subdivision.Feasible (Plane.encode s) ∧ G.subdivision.cost (Plane.encode s) = (G.cost s : Int)) := by
  simp only [criteria ht hc]
  exact ⟨fun _ hf => Plane.le_12_sound hi hf, fun _ hs => Plane.le_12_complete hi hs⟩

theorem budget (hi : G.Incidences) (ht : Tamassia G M) (hc : PolygonCriterion G M)
    (mode : Bool) (k : Int) :
    (∃ f, G.subdivision.Feasible f mode ∧ G.subdivision.cost f ≤ k) ↔
      ∃ s, Representation G M s mode ∧ (G.cost s : Int) ≤ k := by
  simp only [criteria ht hc]
  exact Plane.th_1_budget_for hi k mode

end ConvexOrthogonal.External

