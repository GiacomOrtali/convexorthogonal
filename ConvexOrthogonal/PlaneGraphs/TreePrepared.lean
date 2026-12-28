import ConvexOrthogonal.PlaneGraphs.TreeLayout
import ConvexOrthogonal.Conclusions.InnerInvocation

/-!
# §§3.4 and 6. Construct the actual artificial trees

The counter adds a scan generating and (in §6) filtering four
arc candidates per corner. The two copies of each artificial
tree edge are read directly from the parent slots.
-/
namespace ConvexOrthogonal.Plane
open Flow Network.TreeScan
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {E : Type} [DecidableEq E] {G : Plane E}
    (I : G.subdivision.Indices) (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)

noncomputable def dfsTree : I.net.Spanning G.treeRoot :=
  tree G.subdivision.numbering I.pairs G.treeRoot I.supported
    (network_connected I (part.incidences degree orient) part rot conn faces_ne)

noncomputable def dfsInnerTree : I.innerNet.Spanning (innerRoot I) :=
  tree I.innerNumbering I.innerPairs (innerRoot I) I.innerSupported
    (I.inner_connected (network_connected I (part.incidences degree orient) part rot conn faces_ne))

def dfsCost := G.subdivision.corners + 2 * G.subdivision.arcList.length +
  Network.TreeScan.cost G.subdivision.numbering I.pairs G.treeRoot

def dfsInnerCost := G.subdivision.corners + 3 * G.subdivision.arcList.length +
  Network.TreeScan.cost I.innerNumbering I.innerPairs (innerRoot I)

include part deg faces_ne euler in
theorem dfs_cost : dfsCost I ≤ 2304*G.vertices.length ∧
    dfsInnerCost I ≤ 2304*G.vertices.length := by
  have pos := vertices_positive part (faces_ne (.O,G.outer) (by simp [faces]))
  have nodes := (network_size part deg euler).1
  have corners := corner_count part
  have ends := part.max_edges deg
  have count := G.virtual_count
  have normal := (finish G.subdivision.numbering I.pairs G.treeRoot).2
  have inner := (finish I.innerNumbering I.innerPairs (innerRoot I)).2
  have := I.inner_size
  rw [I.pairs_size] at normal
  rw [dfsCost,dfsInnerCost,Layout.arc_length]
  omega

include part deg rot conn degree faces_ne orient euler in
theorem prepared_trees :
    let T := dfsTree I part rot conn faces_ne degree orient
    let U := dfsInnerTree I part rot conn faces_ne degree orient
    let P := job I T
    let Q := innerJob I U
    dfsCost I ≤ 2304*G.vertices.length ∧ dfsInnerCost I ≤ 2304*G.vertices.length ∧
    P.Input ∧ P.net.Spherical ∧ P.Size G.vertices.length ∧
    Q.Input ∧ Q.net.Spherical ∧ Q.Size G.vertices.length := by
  obtain ⟨a,b⟩ := dfs_cost I part faces_ne deg euler
  obtain ⟨w,x,y⟩ := job_spec I (dfsTree I part rot conn faces_ne degree orient)
    part rot conn faces_ne degree deg orient euler
  exact ⟨a,b,w,x,y,inner_job_spec I (dfsInnerTree I part rot conn faces_ne degree orient)
    part rot conn faces_ne degree deg orient euler⟩

end ConvexOrthogonal.Plane
