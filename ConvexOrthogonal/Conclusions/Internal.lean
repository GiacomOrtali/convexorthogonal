import ConvexOrthogonal.PlaneGraphs.Correctness

/-!
# §6, internal convexity for a fixed embedding

`th:internal-faces-fixed`, combinatorial correctness and optimality.
The running time of the external minimum-cost flow algorithms is separate.
-/
namespace ConvexOrthogonal

/-- The outer radial contraction and deletion of loops leave precisely one
equation. Angular arcs, costs, and internal face subnetworks are unchanged. -/
theorem Layout.contracted_iff {D : Type _} (G : Layout D) (f : D → Angular) :
    G.Feasible f false ↔
    (∀ l ∈ G.vertices, Angular.Balanced l f) ∧
    (G.outer.map (Angular.net ∘ f)).sum = -4 ∧
    ∀ l ∈ G.inner, FaceArcs.Cycle .I (l.map (Angular.net ∘ f)) := by
  simp [Layout.Feasible, Layout.faces, FaceArcs.Balance, PathType.tested]

namespace Plane
variable {E : Type} {G : Plane E}

/-- Exactly the internal noFF tests remain. In particular no condition is
placed on adjacent letters of the outer face. -/
theorem internal_iff (G : Plane E) (s : Shape E) :
    G.Convex s false ↔
      (∀ l ∈ G.vertices, SectorSum l s.sector) ∧
      rot (s.boundary G.outer) = -4 ∧
      ∀ l ∈ G.inner, rot (s.boundary l) = 4 ∧ CyclicNoPair .F (s.boundary l) := by
  simp [Convex, faces, PathType.faceWord, PathType.tested, PathType.critical, PathType.signed]

/-- §6, outer cap count when consecutive T's are permitted. -/
theorem internal_caps {s : Shape E} (h : G.Convex s false) :
    cyclicCaps (s.boundary G.outer) =
      4 + cyclicPairs .T .T (s.boundary G.outer) := by
  have := cyclic_identity (s.boundary G.outer)
  have := ((G.internal_iff s).mp h).2.1
  omega

variable [DecidableEq E]

theorem internal_feasible (hi : G.Incidences) :
    (∃ f, G.subdivision.Feasible f false) ↔ ∃ s, G.Convex s false :=
  th_1_feasible_for hi false

theorem internal_budget (hi : G.Incidences) (k : Int) :
    (∃ f, G.subdivision.Feasible f false ∧ G.subdivision.cost f ≤ k) ↔
      ∃ s, G.Convex s false ∧ (G.cost s : Int) ≤ k :=
  th_1_budget_for hi k false

/-- `th:internal-faces-fixed`. An integral optimum for the contracted network
decodes to an internally convex representation of minimum bend count. -/
theorem th_internal_faces_fixed (hi : G.Incidences) {f}
    (hf : G.subdivision.Feasible f false)
    (best : ∀ g, G.subdivision.Feasible g false → G.subdivision.cost f ≤ G.subdivision.cost g) :
    G.Convex (G.decode f) false ∧ (G.cost (G.decode f) : Int) = G.subdivision.cost f ∧
      ∀ s, G.Convex s false → G.cost (G.decode f) ≤ G.cost s :=
  th_1_optimal_for hi hf best

theorem Fits.cost_bound {s : Shape E} (h : G.Fits s) : G.cost s ≤ 5*G.edges.length := by
  unfold cost
  unfold Fits at h
  generalize G.edges = es at h ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    have hs : G.slots e ≤ 5 := by unfold slots; split <;> decide
    have := h e (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

omit [DecidableEq E] in
private theorem incidence_bound (ls : List (List (Dart E))) (s : Shape E)
    (h : ∀ l ∈ ls, SectorSum l s.sector) : (ls.map List.length).sum ≤ 4*ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have at_vertex := h l (by simp)
    have lower (w : List (Dart E)) :
        (w.length : Int) ≤ (w.map (sectorSize ∘ s.sector)).sum := by
      induction w with
      | nil => simp
      | cons d w ih =>
        have := (sectorSize_bounds (s.sector d)).1
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons,
          Int.natCast_add, Int.natCast_one]
        omega
    have := lower l
    unfold SectorSum at at_vertex
    specialize ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- §6, upper bound on the gap. A comparison cost can in particular be
the minimum bend count without convexity. The handshake identity is
explicit because the basic incidence interface does not count darts. -/
theorem bend_gap (hi : G.Incidences)
    (handshake : (G.vertices.map List.length).sum = 2*G.edges.length)
    {s : Shape E} (h : G.Convex s)
    (best : ∀ u, G.Convex u → G.cost s ≤ G.cost u) (comparison : Nat) :
    G.cost s - comparison ≤ 5*G.edges.length ∧ 5*G.edges.length ≤ 10*G.vertices.length := by
  have fits := Normalization.fits_of_uniform hi h (Normalization.uniform_of_best h best)
  have := fits.cost_bound
  have := incidence_bound _ s h.1
  omega

end Plane
end ConvexOrthogonal
