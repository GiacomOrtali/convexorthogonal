import ConvexOrthogonal.SeriesParallel.NodeCache
import ConvexOrthogonal.SeriesParallel.TraversalSolve

/-!
§4.5 le:all-tables, th:28. Compute a first trial and derive the
two traversal passes, slots and both indexed tables from numbered
tree nodes, the directed incidences and vertex names. The hypothesis
Basic is used only in proofs and follows from the decomposition.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {n : Nat} {ns : List N} {ds : List (Direction D.tree)}

structure Machine {D : Data N E V} {H : Plane E} (c : Cuts D H) (n : Nat) where
  b : NodeIndex D.tree n
  L : Ports D
  I : Instructions D L
  ts : List (Trial D)
  eq : L = c.ports
  layout : I.Layout H ts

variable [DecidableEq V]

structure Setup {D : Data N E V} {H : Plane E} [DecidableEq V] (c : Cuts D H) (n : Nat) where
  b : NodeIndex D.tree n
  t : Traversal D.tree
  r : Trial D
  rs : List (Trial D)
  list : r :: rs = roots D b H.edges
  degree : ∀ i, (t.children i).length ≤ 3

theorem roots_ne (c : Cuts D H) (b : NodeIndex D.tree n)
    (ne : Nonempty (Direction D.tree)) : roots D b H.edges ≠ [] := by
  obtain ⟨d⟩ := ne
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ (c.spec d false).inside_ne
  have hd := (mem_darts x _).mpr (c.input.allEdges x.1)
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f:=trialAt D b) hd)

def numberTable (b : NodeIndex D.tree n) : Addresses N :=
  ⟨n,b.number,b.bound,b.distinct⟩

variable [DecidableEq N]

omit [DecidableEq V] [DecidableEq N] in
private theorem headTail {xs : List (Trial D)} (h : xs ≠ []) : xs.head h :: xs.tail = xs := by
  cases xs
  · contradiction
  · rfl

def setup (c : Cuts D H) (b : NodeIndex D.tree n)
    (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (basic : ∀ i, Basic D i) : Setup c n :=
  let t := Stars.traversal (numberTable (D:=D) b) ds nd full
  let ts := roots D b H.edges
  have h : ts ≠ [] := roots_ne c b ne
  ⟨b,t,ts.head h,ts.tail,headTail h,fun d => (basic (d,false)).bound t⟩

namespace Setup
variable [DecidableEq (Direction D.tree)] {c : Cuts D H} (p : Setup c n)

def slots := p.b.slots p.t p.degree
def order := p.t.order (n+1) p.r.wire.1

omit [DecidableEq N] [DecidableEq (Direction D.tree)] in
theorem ok : p.order.Pairwise Ready := (p.t.sweeps _ _).1

omit [DecidableEq N] [DecidableEq (Direction D.tree)] in
theorem nodup : p.order.Nodup := (p.t.sweeps _ _).2.1

variable (q : Setup c ns.length) (all : ∀ i, i ∈ ns)

omit [DecidableEq N] [DecidableEq (Direction D.tree)] in
include all in
theorem complete : ∀ i, i ∈ q.order := q.t.full all q.r.leaf

omit [DecidableEq N] [DecidableEq (Direction D.tree)] in
include all in
theorem perm (nd : ds.Nodup) (full : ∀ i, i ∈ ds) : q.order.Perm ds :=
  (List.perm_ext_iff_of_nodup q.nodup nd).mpr (fun i => iff_of_true (q.complete all i) (full i))

variable [DecidableEq E]

def assemble (q : Setup c ns.length) (all : ∀ i, i ∈ ns) (j : Addresses V)
    (basic : ∀ i, Basic D i) : Machine c ns.length :=
  let slots := q.slots
  let ds := q.order
  let ports := cachePorts (ds:=ds) j q.t slots c all q.ok q.nodup (q.complete all)
  let a := WireCache.fill slots (selectAt q.t basic) ds
  let gates := cacheGates c ports.property q.t slots basic ds (q.complete all) a rfl
  { b := q.b
    L := ports.val
    I := gates
    ts := q.r :: q.rs
    eq := ports.property
    layout := by
      rw [q.list,show gates = build c ports.property q.t basic from
        cacheGates_eq q.t q.slots c (q.complete all) ports.property basic a rfl]
      exact build_layout c ports.property q.t basic q.b }

end Setup
end ConvexOrthogonal.SPQR.Cuts
