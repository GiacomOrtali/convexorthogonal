import ConvexOrthogonal.SeriesParallel.TraversalGates
import ConvexOrthogonal.SeriesParallel.TraversalSlots
import ConvexOrthogonal.SeriesParallel.WordCost

/-!
§4.5 le:all-tables, th:28. Compute a schedule from the first real
root trial, then run the array algorithm at all real roots.
Numbered nodes with one incident tree wire each suffice. No list
of all directed edges, root marking, or slot-numbering oracle is
required.
-/
namespace ConvexOrthogonal.SPQR
open Direction Plane Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D} {n : Nat}

/-- Use endpoint comparisons to decide direction equality. -/
def Direction.eqByNodes {T : Tree N} [DecidableEq N] : DecidableEq (Direction T) := by
  intro i j
  by_cases a : i.src = j.src
  · by_cases b : i.dst = j.dst
    · exact .isTrue (by cases i; cases j; exact Direction.mk.injEq .. |>.mpr ⟨a,b⟩)
    · exact .isFalse (fun e => b (e ▸ rfl))
  · exact .isFalse (fun e => a (e ▸ rfl))

/-- For dense node identifiers the node number is the identifier itself. -/
def NodeIndex.ofFin {T : Tree (Fin n)} (a : (i : Fin n) → Direction T)
    (h : ∀ i, (a i).src = i) : NodeIndex T n where
  number i := i.val
  bound i := i.isLt
  distinct := fun _ _ e => Fin.ext e
  anchor := a
  source := h

theorem Trial.leaf (t : Trial D) (x : N) (hx : D.tree.adj t.wire.1.dst x) :
    x = t.wire.1.src := by
  have he := D.tree.symm t.wire.1.edge
  rw [t.destination] at hx he
  exact D.leaf t.dart.1 x _ hx he

namespace Instructions
variable [DecidableEq (Direction D.tree)] [DecidableEq E]

def dfsSolve (I : Instructions D L) (b : NodeIndex D.tree n) (mode : Bool)
    (ts : List (Trial D)) : Cost :=
  match ts with
  | [] => none
  | t :: _ =>
    let ds := I.traversal.order (n+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    I.arraySolve s mode ds ts

variable {I : Instructions D L} {ts : List (Trial D)}
    {ns : List N} {all : ∀ i, i ∈ ns} {H : Plane E}

theorem dfs_cost (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (b : NodeIndex D.tree ns.length) (mode : Bool) :
    I.dfsSolve b mode ts = familyCost (Embeds H) := by
  cases ts with
  | nil =>
    have e := close_correct (os:=[]) input.family lay.darts (by simp) mode
    exact e
  | cons t ts =>
    obtain ⟨ok,nd,_⟩ := I.traversal.sweeps (ns.length+1) t.wire.1
    exact array_cost (b.slots I.traversal I.bounded) mode input lay ext ok nd
      (I.traversal.full all t.leaf)

theorem dfs_prices (input : Input H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (I : Instructions D L) (b : NodeIndex D.tree ns.length) (mode : Bool)
    (ts : List (Trial D)) (all : ∀ i, i ∈ ns)
    (m : Nat) (val : I.dfsSolve b mode ts = some m) :
    m ≤ 7 * H.edges.length ∧ m ≤ 14 * H.vertices.length := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    obtain ⟨ok,nd,_⟩ := I.traversal.sweeps (ns.length+1) t.wire.1
    exact I.array_price ns all input deg ok nd (I.traversal.full all t.leaf)
      (b.slots I.traversal I.bounded) mode (t :: ts) m val

end Instructions
end ConvexOrthogonal.SPQR
