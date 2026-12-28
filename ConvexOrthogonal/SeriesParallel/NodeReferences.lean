import ConvexOrthogonal.SeriesParallel.NodeSetup

/-!
§4.5 le:all-tables, th:28. Count the identifiers stored after
preprocessing. A direction reference, a dart reference, a list head
or one array position is one item. The count is for the records of
the algorithm, independent of how a runtime boxes those records.
The fan offset table and input arrays are external to this count.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {n : Nat} {ns : List N} {ds : List (Direction D.tree)}
    {c : Cuts D H} {L : Ports D}

namespace Candidate

def refs : Candidate D → Nat
  | .leaf => 0
  | .series _ _ | .pair _ _ => 2
  | .triple _ _ _ => 3

theorem refs_le (g : Candidate D) : g.refs ≤ 3 := by cases g <;> simp [refs]

end Candidate

def incidenceRefs (u : PoleSpec (Dart E)) := u.inside.length + u.outside.length

theorem incidenceRefs_le (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    {u : PoleSpec (Dart E)} (h : u.OnGraph H) : incidenceRefs u ≤ 4 := by
  obtain ⟨l,hl,e⟩ := h
  rw [incidenceRefs,← List.length_append,e.length_eq]
  exact deg l hl

namespace Setup
variable [DecidableEq V] [DecidableEq (Direction D.tree)]
    (p : Setup c n) (basic : ∀ i, Basic D i)

def fields (i : Wire D) :=
  incidenceRefs (L i).1 + incidenceRefs (L i).2 +
    (selectAt p.t basic i).refs

theorem fields_le (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (eq : L = c.ports) (i : Wire D) :
    p.fields basic (L:=L) i ≤ 11 := by
  subst L
  exact Nat.add_le_add (Nat.add_le_add (incidenceRefs_le deg (c.named _ _))
    (incidenceRefs_le deg (c.named _ _))) (Candidate.refs_le _)

/-- Anchor entries, star heads, star directions, both ordered arrays
of cached values, traversal order, two identifiers per trial, and all
ordered incidence lists and references to children. -/
def records (L : Ports D) :=
  2*n + p.order.length + 2*p.slots.size + p.order.length +
    2*(p.r :: p.rs).length +
    (p.order.map fun d => p.fields basic (L:=L) (d,false) + p.fields basic (L:=L) (d,true)).sum

omit [DecidableEq (Direction D.tree)] in
theorem trial_count : (p.r :: p.rs).length = 2*H.edges.length := by
  rw [p.list,roots,List.length_map,darts_length]

theorem records_le (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (eq : L = c.ports)
    (nodes : n + 2 ≤ 2*H.edges.length)
    (dirs : p.order.length + 6 ≤ 8*H.vertices.length) :
    p.records basic L ≤ 240 * H.vertices.length := by
  have aux (l : List (Direction D.tree)) :
      (l.map fun d => p.fields basic (L:=L) (d,false) + p.fields basic (L:=L) (d,true)).sum
        ≤ 22*l.length := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ih (Nat.add_le_add (p.fields_le basic deg eq _) (p.fields_le basic deg eq _))
  have slot : p.slots.size = 4*n := rfl
  have edges := c.input.part.max_edges deg
  have payload := aux p.order
  rw [records,p.trial_count]
  omega

end Setup
end ConvexOrthogonal.SPQR.Cuts
