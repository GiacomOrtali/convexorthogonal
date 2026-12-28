import ConvexOrthogonal.GeneralBiconnected.FanDirections
import ConvexOrthogonal.GeneralBiconnected.CutDecomposition

/-! §2 de:5, le:spqr. Refine all series cycles simultaneously.
From ordinary cyclic orders, the P bundles and a lower bound of
three on non-Q degrees, construct the normalized decomposition
used by the solvers. Count the resulting nodes and directions. -/
namespace ConvexOrthogonal.SPQR.Cycles
open Cuts
variable {N E V : Type} {D : Data N E V} (C : Cycles D) [DecidableEq N]
    [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    {ns : List N} {ds : List (Direction D.tree)}
    (norm : Normalized D ds) (all : ∀ i, i ∈ ns) (full : ∀ d, d ∈ ds)
    (ne : Nonempty (Direction D.tree))
    (bundlesAt : ∀ i, D.kind i = .P → BundleAt D i)
include norm all full ne bundlesAt in
theorem decomposition : Decomposition C.refineData (C.directions ns ds) :=
  ⟨C.normalized norm (C.directions_full all full),C.directions_full all full,
    ne.map C.lift,C.triangle,C.bundles bundlesAt⟩

variable [DecidableEq E] {H : Plane E}
include norm all full ne in
theorem linear (c : Cuts D H) (nn : ns.Nodup) (nd : ds.Nodup)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    (C.nodes ns).length + 2 ≤ 2*H.edges.length ∧
    (C.directions ns ds).length + 6 ≤ 8*H.vertices.length ∧
    ns.length + (C.links ns).length + 2 ≤ 2*H.edges.length ∧
    ds.length + 2*(C.links ns).length + 6 ≤ 8*H.vertices.length := by
  have n := C.normalized norm (C.directions_full all full)
  have size := n.nodes c.input (C.nodes_nd nn) (C.nodes_full all)
    (C.directions_nd nn nd) (C.directions_full all full) (ne.map C.lift)
  have m := (n.total c.input (C.nodes_nd nn) (C.nodes_full all)
    (C.directions_nd nn nd) (C.directions_full all full) (ne.map C.lift) deg).1
  obtain ⟨u,v⟩ := C.lengths ns ds
  exact ⟨size,m,by rw [← u]; exact size,by rw [← v]; exact m⟩

end ConvexOrthogonal.SPQR.Cycles
