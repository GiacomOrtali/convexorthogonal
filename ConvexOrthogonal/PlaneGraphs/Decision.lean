import ConvexOrthogonal.PlaneGraphs.Connectivity

/-!
# A single augmented optimization (§3.4, `th:1`)

This instantiation puts both artificial directions on **every** existing
arc, rather than selecting a spanning tree. The number remains linear.
The more general `th_1_augmented` also applies to a bidirected spanning
tree. The statements below contain no complexity claim for a solver.
-/

namespace ConvexOrthogonal.Plane
open Flow
variable {E : Type} [DecidableEq E] {G : Plane E}

abbrev ArcIx (G : Plane E) := Layout.Index.Arc G.subdivision.CornerIx
abbrev ExtraIx (G : Plane E) := G.ArcIx ⊕ G.ArcIx

theorem arc_numbers (G : Plane E) :
    Fintype.card G.ArcIx = 4 * G.subdivision.corners ∧
    Fintype.card G.ExtraIx = 8 * G.subdivision.corners := by
  simp only [ArcIx, ExtraIx, Layout.Index.Arc, Layout.CornerIx, Layout.corners,
    Fintype.card_sum, Fintype.card_fin]
  omega

theorem augmented_size (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    Fintype.card G.ArcIx + Fintype.card G.ExtraIx ≤ 288 * G.vertices.length := by
  obtain ⟨eq,eq'⟩ := G.arc_numbers
  have := part.max_edges deg
  have := virtual_count G
  rw [eq,eq',corner_count part]
  omega

/-- Fixed-embedding combinatorial correctness and optimality. The only
premises concern the original plane input. The finite index construction,
existence of the integral optimum and the decoding decision are conclusions. -/
theorem th_1_decision (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices,
      let H := I.net.bidirect (I.net.gamma I.cap + 1)
      let B := Network.excess I.supply
      (∃ f g, I.net.AugOptimal H I.cap B I.supply f g) ∧
      ∀ f g, I.net.AugOptimal H I.cap B I.supply f g →
        ((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a ∧ G.Convex (G.decode a) ∧
          I.net.value (lift f) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, G.Convex s → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ s, G.Convex s) := by
  obtain ⟨I⟩ := part.index
  have hi := part.incidences degree orient
  have links := network_connected I hi part rot conn faces_ne
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  have balance := part.supply I ho euler
  exact ⟨I, th_1_augmented I hi (I.net.bidirect_connected _ links) balance (fun _ => rfl)⟩

end ConvexOrthogonal.Plane
