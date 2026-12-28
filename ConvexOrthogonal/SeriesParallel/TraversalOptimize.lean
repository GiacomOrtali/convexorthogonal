import ConvexOrthogonal.SeriesParallel.TraversalCost

/-!
§4.5 th:28. A version of the proof-carrying optimizer which
computes its own order and slots. Only the cost phase is metered
here. The implementation that materializes a plane eagerly may
append whole lists when rebuilding child expansions.
-/
namespace ConvexOrthogonal.SPQR.Instructions
open Recover Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} (I : Instructions D L) (ns : List N) (all : ∀ i, i ∈ ns)
  [DecidableEq (Direction D.tree)] [DecidableEq E]

def dfsOptimize (b : NodeIndex D.tree ns.length) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts) :
    Outcome H := by
  cases ts with
  | nil =>
    have bad : familyCost (Embeds H) = none := (dfs_cost input lay ext b false).symm
    rw [familyCost,minimum_none] at bad
    exact .impossible (by
      rintro ⟨G,hg,s,h⟩
      exact bad ⟨_,G,hg,s,h,rfl⟩)
  | cons t ts =>
    let ds := I.traversal.order (ns.length+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    have sweeps := I.traversal.sweeps (ns.length+1) t.wire.1
    exact I.optimize ns all s ds _ input lay ext sweeps.1 sweeps.2.1
      (I.traversal.full all t.leaf)

theorem dfs_optimum (b : NodeIndex D.tree ns.length) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts) :
    (I.dfsOptimize ns all b ts input lay ext).value = I.dfsSolve b false ts := by
  rw [dfs_cost input lay ext b false]
  cases ts with
  | nil =>
    exact dfs_cost input lay ext b false
  | cons t ts =>
    exact I.th_28 ns all input lay ext (I.traversal.sweeps _ t.wire.1).1
      (I.traversal.sweeps _ t.wire.1).2.1 (I.traversal.full all t.leaf)
      (b.slots I.traversal I.bounded)

end ConvexOrthogonal.SPQR.Instructions
