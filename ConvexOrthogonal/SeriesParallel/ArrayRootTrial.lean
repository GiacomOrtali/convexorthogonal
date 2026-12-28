import ConvexOrthogonal.SeriesParallel.ArrayClosureCosts

/-! §4.5 co:closure. Sparse pairing of finite offers, reusing the
active edge list for every choice of outer and inner split. -/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} [DecidableEq D] {u v : PoleSpec D}

def combine (A : Key → Run Cost) (B : Split → Key → Run Cost) :=
  (activeKeys A).bind fun xs =>
    Run.winner splits fun a =>
      (activeKeys (B a)).bind fun ys =>
        Run.winner xs fun x => Run.winner ys fun y =>
          Run.attempt ((Run.pure (test a x.1 y.1)).pay .test) fun _ =>
            (Run.pure (some (x.2+y.2))).pay .add

theorem combine_out (A : Key → Run Cost) (B : Split → Key → Run Cost) :
    (combine A B).out = sparse (fun k => (A k).out) (fun a k => (B a k).out) := by
  simp only [combine,Run.bind_out,active_out,Run.winner_out,
    Run.attempt_out,Run.pay_out,Run.pure_out,sparse]
  rfl

def combineLimit (a b : Nat) :=
  (keys.length * a + keys.length) +
  splits.length * ((keys.length * b + keys.length) +
    keys.length * (keys.length * (1+1+2) + 2) + 2)

theorem combine_bound {A : Key → Run Cost} {B : Split → Key → Run Cost} {a b : Nat}
    (h : ∀ i, (A i).Limited a) (g : ∀ j i, (B j i).Limited b) :
    (combine A B).Limited (combineLimit a b) := by
  unfold combine combineLimit
  apply Run.Limited.bind (active_bound h)
  apply Run.limited_winner _ (Nat.le_refl _)
  intro j _
  apply Run.Limited.bind (active_bound (g j))
  apply Run.limited_winner _ (active_size A)
  intro x _
  apply Run.limited_winner _ (active_size (B j))
  intro y _
  exact ((Run.free _).pay .test).attempt ((Run.free _).pay .add)

def closure (mode : Bool) (C : Rows u v) :=
  combine edge (projection mode C)

def closureLimit := combineLimit (255*(1+2)) projectionLimit

theorem closure_out (mode : Bool) (C : Rows u v) :
    (closure mode C).out = sparse edgeLookup (project mode (Rows.read C)) := by
  rw [closure,combine_out]
  exact congrArg₂ sparse (funext edge_out) (funext (fun a => funext (projection_out mode C a)))

theorem closure_bound {C : Rows u v} (h : C.length ≤ StateCode.bound)
    (mode : Bool) : (closure mode C).Limited closureLimit :=
  combine_bound edge_bound (projection_bound h mode)

end ConvexOrthogonal.SPQR.Meter
