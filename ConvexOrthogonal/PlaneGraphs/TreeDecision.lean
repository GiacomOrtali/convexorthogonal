import ConvexOrthogonal.PlaneGraphs.Spanning
import ConvexOrthogonal.PlaneGraphs.Decision
import ConvexOrthogonal.External.Geometry

/-!
# A single optimization with a bidirected spanning tree (§3.4, `th:1`)

Only the parent edges of a rooted spanning tree receive artificial arcs.
Every nonroot node contributes exactly two additional arcs.
The numerical bounds include reverse arcs of capacity zero.
-/

namespace ConvexOrthogonal
open Flow
variable {E : Type} [DecidableEq E] {G : Plane E}

namespace Plane

def treeRoot (G : Plane E) : Layout.Index.Nodes G.subdivision :=
  Layout.Index.collector ⟨0, by simp [Layout.faces]⟩

abbrev TreeIx (G : Plane E) :=
  {x // x ≠ G.treeRoot} ⊕ {x // x ≠ G.treeRoot}

theorem node_count (G : Plane E) :
    Fintype.card (Layout.Index.Nodes G.subdivision) = G.subdivision.nodes := by
  simp [Layout.Index.Nodes, Layout.Index.Node, Layout.VertexIx, Layout.CornerIx,
    Layout.FaceIx, Layout.nodes, Layout.corners, Nat.add_assoc]

theorem tree_count (G : Plane E) :
    Fintype.card G.TreeIx = 2 * (G.subdivision.nodes - 1) := by
  rw [← node_count]
  exact Network.Spanning.count G.treeRoot

theorem tree_size (I : G.subdivision.Indices) (part : G.Partitions)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4) (hne : G.outer ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    let n := G.vertices.length
    Fintype.card (Layout.Index.Nodes G.subdivision) ≤ 37*n + 2 ∧
    Fintype.card G.ArcIx + Fintype.card G.TreeIx ≤ 170*n + 2 ∧
    I.net.gamma I.cap + 1 ≤ 20 * (n : ℝ) + 1 ∧
    Network.excess I.supply ≤ 48 * (n : ℤ) + 4 := by
  obtain ⟨nodes,_,price,_⟩ := network_size part deg euler
  have hv := G.virtual_count
  have he := part.max_edges deg
  have hc := corner_count part
  rw [node_count, tree_count, G.arc_numbers.1, I.gamma_eq]
  refine ⟨nodes, by omega, ?_, ?_⟩
  · exact_mod_cast Nat.add_le_add_right price 1
  · have outer : G.subdivision.outer ≠ [] := by
      cases ho : G.outer with
      | nil => contradiction
      | cons d l => simp [subdivision, ho, visit]
    have := I.positive_supply_bound outer
    omega

theorem th_1_tree (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.net.Spanning G.treeRoot,
      let H := T.artificial (I.net.gamma I.cap + 1)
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
  obtain ⟨T⟩ := Network.spanning_exists I.net links G.treeRoot
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  have balance := part.supply I ho euler
  exact ⟨I,T,th_1_augmented I hi (T.connected _) balance (T.price _)⟩

end Plane

namespace External

/-- Geometric reading of the decision theorem under the two external
characterizations. Both directions quantify over all realizable shapes. -/
theorem th_1_tree {D : Type} {M : Geometry E D}
    (ht : Tamassia G M) (hc : PolygonCriterion G M)
    (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.net.Spanning G.treeRoot,
      let H := T.artificial (I.net.gamma I.cap + 1)
      let B := Network.excess I.supply
      (∃ f g, I.net.AugOptimal H I.cap B I.supply f g) ∧
      ∀ f g, I.net.AugOptimal H I.cap B I.supply f g →
        ((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a ∧ Representation G M (G.decode a) ∧
          I.net.value (lift f) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, Representation G M s → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ s, Representation G M s) := by
  simp only [criteria ht hc]
  exact Plane.th_1_tree part rot conn faces_ne degree orient euler

end External
end ConvexOrthogonal
