import ConvexOrthogonal.SeriesParallel.PriceBound
import ConvexOrthogonal.SeriesParallel.Optimize

/-! §4.5 le:all-tables and th:28. Uniform bounds in terms of the
original graph, covering the whole cache and the final objective. -/
namespace ConvexOrthogonal.SPQR.Instructions
open Plane Plane.Removal Table Direction Price
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} (I : Instructions D L) (ns : List N) (all : ∀ i, i ∈ ns)

theorem side_size (h : Input H) (i : Wire D) :
    (I.expand ns all i).edges.length ≤ H.edges.length :=
  (I.owns ns all i).1.length_le_of_subset (fun e _ => h.allEdges e)

variable [DecidableEq (Direction D.tree)] [DecidableEq E]
  {order : List (Direction D.tree)}

include ns all

theorem row_price (h : Input H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (slots : Slots D.tree) (three : Bool) (i : Wire D) (s : State (L i).1 (L i).2) (n : Nat)
    (mem : (s,some n) ∈ Instructions.read slots (I.fill slots three order) i) :
    n ≤ 14 * H.vertices.length := by
  rw [get_fill,I.computed ns all three ok nd full] at mem
  have := Price.rows three _ s n mem
  have := I.side_size ns all h i
  have := h.part.max_edges deg
  omega

theorem trial_price (h : Input H)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (slots : Slots D.tree) (three : Bool) (t : Trial D) (n : Nat)
    (val : sparse edgeLookup (project three
      (Rows.read (Instructions.read slots (I.fill slots three order) t.wire))) = some n) :
    n ≤ 7 * H.edges.length := by
  rw [get_fill,I.computed ns all three ok nd full] at val
  have := Price.closure three (Price.read (Price.rows three (I.expand ns all t.wire))) n val
  have he := (I.real_edge_perm ns all h t).length_eq
  rw [List.length_cons] at he
  omega

theorem array_price (h : Input H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (slots : Slots D.tree) (three : Bool) (ts : List (Trial D)) (n : Nat)
    (val : I.arraySolve slots three order ts = some n) :
    n ≤ 7 * H.edges.length ∧ n ≤ 14 * H.vertices.length := by
  unfold arraySolve at val
  obtain ⟨t,_,e⟩ := Recover.memBest val
  have := I.trial_price ns all h ok nd full slots three t n e
  have := h.part.max_edges deg
  omega

end ConvexOrthogonal.SPQR.Instructions
