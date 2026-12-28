import ConvexOrthogonal.SeriesParallel.CompactSelect
import ConvexOrthogonal.SeriesParallel.TraversalCost

/-! §4.5 th:28. Cost of picking the first optimal real root in
the same array, including a new score calculation at each probe. -/
namespace ConvexOrthogonal.SPQR.Meter
open Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {n : Nat} [DecidableEq (Direction D.tree)] [DecidableEq E]

def rootScan (s : Slots D.tree) (a : Cache L) (n : Nat) (ts : List (Trial D)) :=
  Run.seek (trial s false a) n ts

def rootScore (s : Slots D.tree) (a : Cache L) (t : Trial D) :=
  sparse edgeLookup (project false (Rows.read (Instructions.read s a t.wire)))

theorem rootScan_out (s : Slots D.tree) (a : Cache L) (ts : List (Trial D))
    (h : best ts (rootScore s a) = some n) :
    (rootScan s a n ts).out = some (Recover.argmin ts (rootScore s a) h).val :=
  Run.seek_argmin _ _ (fun t => by rw [trial,Run.pay_out,closure_out]; rfl) _ h

theorem rootScan_bound (s : Slots D.tree) {a : Cache L} (h : Valid s a)
    (n : Nat) (ts : List (Trial D)) :
    (rootScan s a n ts).Limited (ts.length * (closureLimit + 1 + 1)) :=
  Run.limited_seek (fun t _ => trial_bound s false h t) (Nat.le_refl _)

def rootFactor := (events.length + generateLimit + 20) * (4 * (closureLimit + 1 + 1))

theorem rootScan_linear {H : Plane E} {I : Instructions D L} {ts : List (Trial D)}
    (input : Input H) (lay : I.Layout H ts) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (s : Slots D.tree) (ds : List (Direction D.tree)) (n : Nat) :
    (rootScan s (I.fill s false ds) n ts).addressed ≤ rootFactor * H.vertices.length := by
  have lab := congrArg List.length lay.darts
  rw [List.length_map,darts_length] at lab
  have := input.part.max_edges deg
  have bound : ts.length ≤ 4 * H.vertices.length := by omega
  have valid := (fill_bound I s false ds).1
  rw [fill_out] at valid
  have scan := (rootScan_bound s valid n ts).weaken (Nat.mul_le_mul_right _ bound)
  rw [rootFactor,Nat.mul_assoc,Nat.mul_right_comm 4]
  exact scan.addressed

end ConvexOrthogonal.SPQR.Meter
