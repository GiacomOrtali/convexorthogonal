import ConvexOrthogonal.PlaneGraphs.Subdivision
import ConvexOrthogonal.PlaneGraphs.Normalization

/-! §§3.3–3.4. The integral flow formulation for an arbitrary fixed embedding.
A flow is projected onto its angular arcs. Feasibility quantifies all remaining
arcs, of zero cost. No upper bound on the number of input bends is assumed
in either comparison of the optimization problems. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} [DecidableEq E] {G : Plane E}

def decode (G : Plane E) (f : SubDart E → Angular) : Shape E :=
  G.unsplit (Angular.decode ∘ f)

def encode (s : Shape E) : SubDart E → Angular := Angular.encode ∘ splitSectors s

theorem le_12_sound_for {outerTest : Bool} (hi : G.Incidences) {f} (hf : G.subdivision.Feasible f outerTest) :
    G.Convex (G.decode f) outerTest ∧ (G.cost (G.decode f) : Int) ≤ G.subdivision.cost f := by
  obtain ⟨hr, hle⟩ := Layout.sound (subdivision_covered hi) hf
  obtain ⟨ho,hc⟩ := (sectors_iff hi outerTest).mp hr
  rw [unsplit_cost ho] at hle
  exact ⟨hc,hle⟩

/-- Only the length bounds of le:10 are needed here. -/
theorem le_12_complete_for {outerTest : Bool} (hi : G.Incidences) {s} (hs : G.Convex s outerTest) (h : G.Fits s) :
    G.subdivision.Feasible (encode s) outerTest ∧ G.subdivision.cost (encode s) = (G.cost s : Int) := by
  have hr : G.subdivision.Sectors (splitSectors s) outerTest := by
    refine (sectors_iff hi outerTest).mpr ⟨split_opposite G s,hs.1,?_⟩
    intro q hq
    simpa only [split_boundary h q.2 (hi.listed q hq)] using hs.2 q hq
  obtain ⟨hf,he⟩ := Layout.complete (subdivision_degree hi) hr
  exact ⟨hf,he.trans (split_cost h)⟩

theorem th_1_feasible_for (hi : G.Incidences) (outerTest : Bool) :
    (∃ f, G.subdivision.Feasible f outerTest) ↔ ∃ s, G.Convex s outerTest := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,(le_12_sound_for hi hf).1⟩
  · intro h
    obtain ⟨s,hs,_,_,fits⟩ := Normalization.le_10 hi h
    exact ⟨_,(le_12_complete_for hi hs fits).1⟩

/-- Equality of the attainable budget thresholds, including negative budgets. -/
theorem th_1_budget_for (hi : G.Incidences) (k : Int) (outerTest : Bool) :
    (∃ f, G.subdivision.Feasible f outerTest ∧ G.subdivision.cost f ≤ k) ↔
      ∃ s, G.Convex s outerTest ∧ (G.cost s : Int) ≤ k := by
  constructor
  · rintro ⟨f,hf,le⟩
    obtain ⟨hs,h⟩ := le_12_sound_for hi hf
    exact ⟨_,hs,Int.le_trans h le⟩
  · rintro ⟨s,hs,le⟩
    obtain ⟨v,hv,best,_,fits⟩ := Normalization.le_10 hi ⟨s,hs⟩
    obtain ⟨hf,eq⟩ := le_12_complete_for hi hv fits
    have := best s hs
    exact ⟨_,hf,by omega⟩

theorem th_1_optimal_for {outerTest : Bool} (hi : G.Incidences) {f} (hf : G.subdivision.Feasible f outerTest)
    (best : ∀ g, G.subdivision.Feasible g outerTest → G.subdivision.cost f ≤ G.subdivision.cost g) :
    G.Convex (G.decode f) outerTest ∧ (G.cost (G.decode f) : Int) = G.subdivision.cost f ∧
      ∀ s, G.Convex s outerTest → G.cost (G.decode f) ≤ G.cost s := by
  obtain ⟨hc,le⟩ := le_12_sound_for hi hf
  have lb (s) (hs : G.Convex s outerTest) : G.subdivision.cost f ≤ (G.cost s : Int) := by
    obtain ⟨g,hg,h⟩ := (th_1_budget_for hi (G.cost s) outerTest).mpr ⟨s,hs,Int.le_refl _⟩
    exact Int.le_trans (best g hg) h
  exact ⟨hc,Int.le_antisymm le (lb _ hc),fun s hs => by have := lb s hs; omega⟩

/-- An optimum integral flow exists whenever a shape exists. -/
theorem optimal_flow_exists {outerTest : Bool} (hi : G.Incidences)
    (hs : ∃ s, G.Convex s outerTest) :
    ∃ f, G.subdivision.Feasible f outerTest ∧
      ∀ g, G.subdivision.Feasible g outerTest → G.subdivision.cost f ≤ G.subdivision.cost g := by
  obtain ⟨s, valid, best, _, fits⟩ := Normalization.le_10 hi hs
  obtain ⟨hf, eq⟩ := le_12_complete_for hi valid fits
  refine ⟨_, hf, ?_⟩
  intro g hg
  obtain ⟨ok, le⟩ := le_12_sound_for hi hg
  have := best _ ok
  omega

/-! Specialization for the full convexity requirement in §3. -/
theorem le_12_sound (hi : G.Incidences) {f} (hf : G.subdivision.Feasible f) :
    G.Convex (G.decode f) ∧ (G.cost (G.decode f) : Int) ≤ G.subdivision.cost f :=
  le_12_sound_for hi hf

theorem le_12_complete (hi : G.Incidences) {s} (hs : G.Convex s) (h : G.Fits s) :
    G.subdivision.Feasible (encode s) ∧ G.subdivision.cost (encode s) = (G.cost s : Int) :=
  le_12_complete_for hi hs h

theorem th_1_feasible (hi : G.Incidences) :
    (∃ f, G.subdivision.Feasible f) ↔ ∃ s, G.Convex s :=
  th_1_feasible_for hi true

theorem th_1_budget (hi : G.Incidences) (k : Int) :
    (∃ f, G.subdivision.Feasible f ∧ G.subdivision.cost f ≤ k) ↔
      ∃ s, G.Convex s ∧ (G.cost s : Int) ≤ k :=
  th_1_budget_for hi k true

theorem th_1_optimal (hi : G.Incidences) {f} (hf : G.subdivision.Feasible f)
    (best : ∀ g, G.subdivision.Feasible g → G.subdivision.cost f ≤ G.subdivision.cost g) :
    G.Convex (G.decode f) ∧ (G.cost (G.decode f) : Int) = G.subdivision.cost f ∧
      ∀ s, G.Convex s → G.cost (G.decode f) ≤ G.cost s :=
  th_1_optimal_for hi hf best

end ConvexOrthogonal.Plane
