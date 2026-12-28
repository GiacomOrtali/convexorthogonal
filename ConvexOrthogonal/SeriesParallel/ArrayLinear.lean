import ConvexOrthogonal.SeriesParallel.ArrayWork

/-!
§4.5 le:all-tables, co:closure and th:28. Linear event counts for
both pole orientations, all directed messages and all real darts.

The input includes the normalized instruction data and adjacency
indices. Each use of a slot index, equality on identifiers and
destructive update of an unaliased array cell is a unit operation.
Slots.exists_numbering proves existence only. Executing List.idxOf
at each access would not be a constant-time addressing scheme.
These statements count table evaluation and the cost scan. They do
not charge preprocessing of the SPQR decomposition or reconstruction.
-/
namespace ConvexOrthogonal.SPQR
open Direction Plane Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

namespace Meter

def linearFactor := (8 + 8 * updateLimit) + 4 * trialLimit

theorem linear {s : Slots D.tree} {ds : List (Direction D.tree)} {ts : List (Trial D)}
    {n : Nat} (I : Instructions D L) (mode : Bool)
    (array : s.size ≤ 8*n) (passes : ds.length ≤ 8*n) (roots : ts.length ≤ 4*n) :
    (solve I s mode ds ts).Limited (linearFactor*n) := by
  apply (solve_bound I s mode ds ts).weaken
  rw [linearFactor,Nat.add_mul,Nat.add_mul,Nat.mul_right_comm 8 updateLimit,
    Nat.mul_right_comm 4 trialLimit]
  exact Nat.add_le_add (Nat.add_le_add array (Nat.mul_le_mul_right _ passes))
    (Nat.mul_le_mul_right _ roots)

end Meter

namespace Instructions
variable {I : Instructions D L} {ts : List (Trial D)}
    {ns : List N} {all : ∀ n, n ∈ ns} {H : Plane E}

theorem linear_events (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (root : N)
    (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) (ht : ts ≠ []) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧ (∀ i ∈ down, i.contains root) ∧
      slots.size = (up ++ down).length ∧ slots.size + 6 ≤ 8*H.vertices.length ∧
      ts.length ≤ 4*H.vertices.length ∧
      ∀ mode,
        let run := Meter.solve I slots mode (up ++ down) ts
        run.out = I.arraySolve slots mode (up ++ down) ts ∧
        run.out = familyCost (Embeds H) ∧
        ∀ event, run.count event ≤ Meter.linearFactor*H.vertices.length := by
  obtain ⟨s,u,v,p,a,b,sz,n,m,opt⟩ :=
    linear_passes input lay ext nn deg root ds nd full ht
  refine ⟨s,u,v,p,a,b,sz,n,m,?_⟩
  intro mode
  have eq := Meter.solve_out I s mode (u ++ v) ts
  exact ⟨eq,eq.trans (opt mode),Meter.linear I mode (by omega) (by omega) m⟩

end Instructions
end ConvexOrthogonal.SPQR
