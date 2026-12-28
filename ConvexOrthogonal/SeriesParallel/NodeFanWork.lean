import ConvexOrthogonal.SeriesParallel.NodeFanIndex
import ConvexOrthogonal.GeneralBiconnected.FanDirections

/-!
§2 de:5, §4.5 le:all-tables and th:28. Count the emission of the
triangle-fan lists and the construction of the direct addresses.
For points we count one old-node visit and one cell per element in
each of finRange, map and concatenation. For the directed edges
we count the mapped cells and the cells in each left operand of
append. Access to counts and ranks in the numbered skeletons and
the local maps are constant-time operations. The work estimate
also charges each offset read and the addition that locates an
anchor inside its block.
-/
namespace ConvexOrthogonal.SPQR.Cycles
open Meter
variable {N E V X : Type} {D : Data N E V}

def listCharge (x : Run (List X)) :=
  x.count .row + x.count .allocate + x.count .product + x.count .store

def emitPoints (count : N → Nat) (f : ∀ i, Fin (count i) → X) :
    List N → Run (List X)
  | [] => Run.pure []
  | i :: ns =>
    let k := count i
    let l := (List.finRange k).map (f i)
    ((((emitPoints count f ns).map (l ++ ·)).pay .row).pay .allocate k).pay .product k
      |>.pay .store k

theorem emitPoints_spec (ns : List N) (count : N → Nat) (f : ∀ i, Fin (count i) → X) :
    let run := emitPoints count f ns
    run.out = points ns count f ∧ run.count .row = ns.length ∧
    run.count .allocate = run.out.length ∧ run.count .product = run.out.length ∧
    run.count .store = run.out.length := by
  induction ns with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons i ns ih =>
    obtain ⟨out,row,alloc,prod,store⟩ := ih
    simp [emitPoints,Run.map,Run.pay,row,alloc,prod,store,out,points,Nat.add_comm]

variable (C : Cycles D)

def emitNodes (ns : List N) :=
  emitPoints (fun i => C.extra i + 1) (fun i k => (⟨i,k⟩ : C.Node)) ns

theorem emitNodes_spec (ns : List N) :
    (C.emitNodes ns).out = C.nodes ns ∧
    listCharge (C.emitNodes ns) = ns.length + 3*(C.nodes ns).length := by
  obtain ⟨e,r,a,p,s⟩ := emitPoints_spec ns (fun i => C.extra i + 1)
    (fun i k => (⟨i,k⟩ : C.Node))
  refine ⟨e,?_⟩
  unfold listCharge emitNodes
  rw [r,a,p,s,e,nodes]
  omega

variable [DecidableEq N]

def emitLinks (ns : List N) := emitPoints C.extra C.diagonal ns

def emitDirections (ns : List N) (ds : List (Direction D.tree)) :=
  let v := C.emitLinks ns
  let lifted := ds.map C.lift
  let out := v.map fun l => lifted ++ (l ++ l.map Direction.flip)
  (out.pay .product (ds.length + v.out.length)).pay .store (lifted.length + v.out.length)

theorem emitDirections_spec (ns : List N) (ds : List (Direction D.tree)) :
    (C.emitDirections ns ds).out = C.directions ns ds ∧
    listCharge (C.emitDirections ns ds) =
      ns.length + 5*(C.links ns).length + 2*ds.length := by
  obtain ⟨e,r,a,p,s⟩ := emitPoints_spec ns C.extra C.diagonal
  constructor
  · simp only [emitDirections,emitLinks,Run.pay_out,Run.map_out,e,directions,links]
  · simp [listCharge,emitDirections,emitLinks,Run.pay,Run.map,r,a,p,s,e,links]
    omega

/-- prepareWork counts scans on the given old identifiers, plus
one read of the width per old node and one offset read and addition
per store in the new anchor array. -/
def prepareWork (j : Addresses N) (ns : List N) (ds : List (Direction D.tree)) :=
  let out := C.directions ns ds
  listCharge (C.emitNodes ns) + listCharge (C.emitDirections ns ds) +
    C.indexWork j ns out + ns.length + 2*out.length

variable {j : Addresses N} {ns : List N} {ds : List (Direction D.tree)} {m n : Nat}

theorem prepare_eq (hj : j.size = ns.length) :
    C.prepareWork j ns ds =
      5*ns.length + 5*(C.nodes ns).length + 5*(C.directions ns ds).length := by
  obtain ⟨u,v⟩ := C.lengths ns ds
  simp only [prepareWork,(C.emitNodes_spec ns).2,(C.emitDirections_spec ns ds).2,C.indexWork_eq]
  omega

theorem prepare_linear (hj : j.size = ns.length)
    (nodes : (C.nodes ns).length + 2 ≤ 2*m)
    (dirs : (C.directions ns ds).length + 6 ≤ 8*n) (deg : m ≤ 2*n) :
    C.indexWork j ns (C.directions ns ds) ≤ 24*n ∧ C.prepareWork j ns ds ≤ 80*n := by
  have := (C.lengths ns ds).1
  rw [C.indexWork_eq,C.prepare_eq hj]
  omega

end ConvexOrthogonal.SPQR.Cycles
