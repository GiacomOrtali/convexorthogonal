import ConvexOrthogonal.SeriesParallel.TraversalSolve
import ConvexOrthogonal.SeriesParallel.ArrayTotal

/-!
§4.5 le:all-tables, co:closure and th:28. Account for constructing
the order, indexing at the gates and trials, filling the array,
and scanning the closing choices. A local address computation is
charged for a node number and anchor, one gate, up to three flips,
and up to four direction comparisons. Node numbers, incident pointers,
gate and port data are inputs. Counts refer to finite scans, with
constant-time access to those inputs and array cells. They do not
measure Lean allocation costs or the preprocessing of the SPQR tree.
-/
namespace ConvexOrthogonal.SPQR
open Direction Plane Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D} {n : Nat}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

namespace Meter
variable {A : Type} {x : Run A} {k : Nat}

def Run.addressed (x : Run A) := x.charge + 10*(x.count .fetch + x.count .store)

theorem Run.Limited.addressed (h : x.Limited k) :
    x.addressed ≤ (events.length + generateLimit + 20) * k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add h.charge (by have := h .fetch; have := h .store; omega)

def directFactor := 20 + (events.length + generateLimit + 20) * (linearFactor*2)

end Meter

namespace Instructions
variable {I : Instructions D L} {ts : List (Trial D)}
    {ns : List N} {H : Plane E}

def dfsWork (I : Instructions D L) (b : NodeIndex D.tree n) (mode : Bool)
    (ts : List (Trial D)) : Nat :=
  match ts with
  | [] => 0
  | t :: _ =>
    let ds := I.traversal.order (n+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    I.traversal.steps (n+1) t.wire.1 + (Meter.solve I s mode ds ts).addressed

theorem dfs_work (input : Input H) (lay : I.Layout H ts)
    (all : ∀ i, i ∈ ns) (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (b : NodeIndex D.tree ns.length) (mode : Bool) :
    I.dfsWork b mode ts ≤ Meter.directFactor * H.vertices.length := by
  cases ts with
  | nil => exact Nat.zero_le _
  | cons t ts =>
    let ds := I.traversal.order (ns.length+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    have nd : ds.Nodup := (I.traversal.sweeps _ _).2.1
    have writes := I.linear_writes ns all t input deg nn ds nd
    have node := I.node_bound ns all t input nn
    have steps := I.traversal.steps_eq all t.wire.1
    have size : s.size = 4*ns.length := rfl
    have ord : ds.length = 2*(I.traversal.up (ns.length+1) t.wire.1).length :=
      I.traversal.order_length _ _
    have lab := congrArg List.length lay.darts
    rw [List.length_map,darts_length] at lab
    have := input.part.max_edges deg
    have cost := Meter.linear (s:=s) (ds:=ds) (ts:=t::ts)
      (n:=2*H.vertices.length) I mode (by omega) (by omega) (by omega)
    rw [dfsWork,Meter.directFactor,Nat.add_mul]
    apply Nat.add_le_add (by omega)
    rw [Nat.mul_assoc _ (Meter.linearFactor*2),Nat.mul_assoc Meter.linearFactor]
    exact cost.addressed

theorem dfs_linear (input : Input H) (lay : I.Layout H ts)
    (all : ∀ i, i ∈ ns) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (b : NodeIndex D.tree ns.length) (mode : Bool) :
    I.dfsSolve b mode ts = familyCost (Embeds H) ∧
    I.dfsWork b mode ts ≤ Meter.directFactor * H.vertices.length ∧
    (∀ i, b.position I.traversal i + 1 ≤ 4 ∧
      (b.options I.traversal i.src).length ≤ 4) ∧
    (∀ m, I.dfsSolve b mode ts = some m →
      m ≤ 7 * H.edges.length ∧ m ≤ 14 * H.vertices.length) :=
  ⟨dfs_cost input lay ext b mode,dfs_work input lay all nn deg b mode,
    b.local_cost I.traversal I.bounded,dfs_prices input deg I b mode ts all⟩

end Instructions
end ConvexOrthogonal.SPQR
