import ConvexOrthogonal.PlaneGraphs.IndexBudget
import ConvexOrthogonal.PlaneGraphs.TreePrepared

/-!
§§3.4 and 6. End-to-end preparation of the indexed supports and
artificial trees. Each bound charges its own preparation from the
original numbered plane input. The subsequent numerical passes,
solver and recovery costs are separate.
-/
namespace ConvexOrthogonal.Plane
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {E : Type} [DecidableEq E] {G : Plane E}
    (a : G.Numbers) (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)

include deg euler in
theorem prepared_indices :
    let hne := faces_ne (.O,G.outer) (by simp [faces])
    let I := scanIndex part hne a
    let T := dfsTree I part rot conn faces_ne degree orient
    let U := dfsInnerTree I part rot conn faces_ne degree orient
    let P := job I T
    let Q := innerJob I U
    scanWork part hne a + dfsCost I ≤ 4760*G.vertices.length ∧
    scanWork part hne a + dfsInnerCost I ≤ 4760*G.vertices.length ∧
    P.Input ∧ P.net.Spherical ∧ P.Size G.vertices.length ∧
    Q.Input ∧ Q.net.Spherical ∧ Q.Size G.vertices.length := by
  intro hne I T U P Q
  obtain ⟨p,q,spec⟩ := prepared_trees I part rot conn faces_ne degree deg orient euler
  have work := scan_work a part hne deg euler
  refine ⟨?_,?_,spec⟩
  · exact (Nat.add_le_add work p).trans (by omega)
  · exact (Nat.add_le_add work q).trans (by omega)

end ConvexOrthogonal.Plane
