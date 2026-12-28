import ConvexOrthogonal.SeriesParallel.NodeReferences

/-!
§4.5 le:all-tables, th:28. Preprocessing scans for a normalized
tree with triangular S nodes. A local lookup (including the bounded
slot address), cell visit and comparison of identifiers each count
as a unit. The estimates bill all combinations and all tests even
when the first successful candidate ends the search. They do not
measure memory management, arithmetic on arbitrary-size names or
the implementation of skeleton access.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {n : Nat} {ns : List N} {ds : List (Direction D.tree)} {c : Cuts D H}

namespace Candidate
variable (t : Traversal D.tree)

/-- Charge the row lookup and four incidences, construction of the
list of oriented wires, the two products and the maps and appends.
For each candidate, charge one scan step, the kind, three pairwise
comparisons, six endpoint comparisons and three membership searches
and a three-way coverage test over all children. Charge four more
row lookups with four incidences each in case the orientation test
rebuilds the child list at each occurrence. -/
def search (i : Wire D) : Nat :=
  let cs := t.children i.1
  let ws := choices D cs
  let ps := ws.product ws
  let gs := candidates D cs
  5 + cs.length + 4*ws.length + 8*(ps.length + (ws.product ps).length) +
    6*gs.length + gs.length * (31 + 6*cs.length)

theorem search_le {i : Wire D} (h : Basic D i) : search t i ≤ 20000 := by
  let ws := choices D (t.children i.1)
  have m := h.bound t
  have n : ws.length ≤ 6 := by unfold ws; rw [size]; omega
  have pairs : (ws.product ws).length ≤ 36 :=
    (List.length_product ws ws).le.trans (Nat.mul_le_mul n n)
  have triples : (ws.product (ws.product ws)).length ≤ 216 :=
    (List.length_product ws (ws.product ws)).le.trans (Nat.mul_le_mul n pairs)
  have g := bound t i h
  have v := Nat.mul_le_mul g (Nat.add_le_add (Nat.le_refl 31) (Nat.mul_le_mul_left 6 m))
  unfold ws at n pairs triples
  dsimp only [search]
  omega

end Candidate

namespace Setup
variable [DecidableEq V] [DecidableEq (Direction D.tree)] [DecidableEq N] [DecidableEq E]
    (p : Setup c n) (j : Addresses V)

/-- Initialize stars, reserve their row heads and fill one linked
entry per directed incidence. Generate and inspect the trials, take
the two passes, and fill the ordered pole and instruction tables.
The anchor array is charged separately by NodeIndex.charge. -/
def scans : Nat :=
  n + 3*p.order.length + 8*(p.r :: p.rs).length +
  p.t.steps (n+1) p.r.wire.1 +
  charges D H j p.t p.slots p.order +
  p.slots.size + WireCache.visits (Candidate.search p.t) p.order

variable (q : Setup c ns.length)
    (all : ∀ i, i ∈ ns) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (basic : ∀ i, Basic D i)

include all deg basic in
theorem scans_le (hj : j.size = H.vertices.length)
    (nodes : ns.length + 2 ≤ 2*H.edges.length)
    (dirs : q.order.length + 6 ≤ 8*H.vertices.length) :
    q.scans j ≤ 330000 * H.vertices.length := by
  have v := WireCache.limit (c:=Candidate.search q.t) (fun i => Candidate.search_le q.t (basic i)) q.order
  have w := linear j q.t q.slots all q.ok q.nodup (q.complete all) deg c q.degree
  have steps := q.t.steps_eq all q.r.wire.1
  have len : q.order.length = 2*(q.t.up (ns.length+1) q.r.wire.1).length :=
    q.t.order_length _ _
  have small : q.slots.size = 4*ns.length := rfl
  have edge := c.input.part.max_edges deg
  rw [scans,q.trial_count]
  omega

end Setup
end ConvexOrthogonal.SPQR.Cuts
