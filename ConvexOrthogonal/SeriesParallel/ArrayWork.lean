import ConvexOrthogonal.SeriesParallel.ArrayFill
import ConvexOrthogonal.SeriesParallel.ArrayRootTrial

/-!
§4.5 co:closure and th:28. One scan over all real root darts
on the very same array built by the two passes.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Direction Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

variable (I : Instructions D L) (s : Slots D.tree) (mode : Bool)
    (a : Cache L) (d : Direction D.tree) (ds : List (Direction D.tree))

def trial (t : Trial D) :=
  let C := Instructions.read s a t.wire
  (closure mode C).pay .fetch

def solve (ts : List (Trial D)) :=
  (fill I s mode ds).bind fun cache => Run.winner ts (trial s mode cache)

theorem solve_out (ts : List (Trial D)) :
    (solve I s mode ds ts).out = I.arraySolve s mode ds ts := by
  rw [solve,Run.bind_out,fill_out,Run.winner_out]
  unfold Instructions.arraySolve
  apply congrArg (best ts)
  funext t
  rw [trial,Run.pay_out,closure_out]

variable {a}

theorem trial_bound (h : Valid s a) (t : Trial D) :
    (trial s mode a t).Limited (closureLimit + 1) :=
  (closure_bound ((h.2 _).fetch t.wire) mode).pay .fetch

def trialLimit := closureLimit + 1 + 2

theorem solve_bound (ts : List (Trial D)) :
    (solve I s mode ds ts).Limited
      (s.size + ds.length * updateLimit + ts.length * trialLimit) := by
  obtain ⟨valid,cost⟩ := fill_bound I s mode ds
  apply Run.Limited.bind cost
  exact Run.limited_winner (fun t _ => trial_bound s mode valid t) (Nat.le_refl _)

end ConvexOrthogonal.SPQR.Meter
