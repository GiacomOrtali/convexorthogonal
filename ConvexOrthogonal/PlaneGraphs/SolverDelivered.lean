import ConvexOrthogonal.PlaneGraphs.SolverRecords
import ConvexOrthogonal.PlaneGraphs.SolverVisits

/-! §§3.4 and 6. The actual generated solver and rounder records for
both requests, including the tree price and capacity. -/
namespace ConvexOrthogonal.Plane.Report
open Flow Network External
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices)

theorem sent (T : I.net.Spanning G.treeRoot) :
    let p := (treeFile I T).split
    Delivered (job I T) p.pack p.circle.pack p.send :=
  delivered (tree_valid I T)

theorem sent_inner (T : I.innerNet.Spanning (innerRoot I)) :
    let p := (contractFile I T).split
    Delivered (innerJob I T) p.pack p.circle.pack p.send :=
  delivered (contract_valid I T)

def Limited {V A : Type} (G : Plane E) (F : File V A) :=
  F.vertices.visits ≤ 10*G.subdivision.nodes ∧
  F.vertices.xs.length ≤ G.subdivision.nodes ∧
  F.arcs.visits ≤ 6*(4*G.subdivision.corners) ∧
  F.arcs.xs.length ≤ 4*G.subdivision.corners

theorem lengths (G : Plane E) :
    (supplyList G).xs.length = G.subdivision.nodes ∧
    (supplyList G).visits = 4*G.subdivision.nodes ∧
    (arcList G).xs.length = 4*G.subdivision.corners ∧
    (arcList G).visits = 4*(4*G.subdivision.corners) :=
  ⟨nodes_length G,congrArg (4*·) (nodes_length G),G.subdivision.arc_length,
    congrArg (4*·) G.subdivision.arc_length⟩

theorem base_limited : Limited G (base I) := by
  obtain ⟨a,b,c,d⟩ := lengths G
  simp only [Limited,base,a,b,c,d]
  omega

theorem contract_limited : Limited G (contracted I) := by
  obtain ⟨_,_,c,d⟩ := lengths G
  have x := (Listing.fins _).select_count (fun j => I.ty j = .I)
  have y := (arcList G).select_count I.keep
  have f (n) : (Listing.fins n).visits = 4*n := congrArg (4*·) List.length_finRange
  have g (n) : (Listing.fins n).xs.length = n := List.length_finRange
  simp only [Limited,contracted,contractNodes,base,Listing.plus_count,Listing.plus_work,
    Listing.select_work,f,g,Layout.nodes,Layout.corners] at *
  omega

/-- Precompute the cost flags, scan the virtual list for the
penalty and the full node list for the supply sum. -/
def initial :=
  2*I.paid.length + G.subdivision.virtual.length +
    (supplyList G).visits + 2*(supplyList G).xs.length

def fileCost (T : I.net.Spanning G.treeRoot) :=
  initial I + (treeFile I T).prepare

def innerFileCost (T : I.innerNet.Spanning (innerRoot I)) :=
  initial I + (contractFile I T).prepare

variable (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hne : G.outer ≠ [])

include part deg euler hne in
theorem file_bound {V A : Type} [DecidableEq V] (F : File V A) (lim : Limited G F)
    (r : V) (parent : {v // v ≠ r} → V) (B M : ℤ) :
    initial I + (F.tree r parent B M).prepare ≤ 28000*G.vertices.length := by
  have p := vertices_positive part hne
  have m := part.max_edges deg
  have n := (network_size part deg euler).1
  have v := G.virtual_count
  have k := corner_count part
  have len : I.paid.length ≤ G.subdivision.corners := by
    have le := Finset.card_le_univ I.paid.toFinset
    rw [List.toFinset_card_of_nodup I.paid_unique,Fintype.card_fin] at le
    exact le
  have x := F.tree_bound r parent B M
  obtain ⟨a,b,c,d⟩ := lim
  rw [initial,(lengths G).1,(lengths G).2.1]
  omega

include part deg euler hne in
theorem files_linear :
    (∀ T, fileCost I T ≤ 28000*G.vertices.length) ∧
    (∀ T, innerFileCost I T ≤ 28000*G.vertices.length) :=
  ⟨fun T => file_bound I part deg euler hne _ (base_limited I) _ T.parent _ _,
    fun T => file_bound I part deg euler hne _ (contract_limited I) _ T.parent _ _⟩

end ConvexOrthogonal.Plane.Report
