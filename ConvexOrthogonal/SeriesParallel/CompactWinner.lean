import ConvexOrthogonal.SeriesParallel.CompactSelect
import ConvexOrthogonal.SeriesParallel.ArrayClosureCosts
import ConvexOrthogonal.SeriesParallel.RecoverClosure

/-!
§4.5 co:closure. Second pass over the active keys. In this direction
Recover.winner can recalculate the active sets inside the nested
minimizers, so this meter explicitly charges for the repeated calls.
-/
namespace ConvexOrthogonal.SPQR.Meter.Closing
open Plane.Removal Table
variable {n : Nat}
abbrev Priced := Key × Nat

def value (a : Split) (x y : Priced) :=
  Run.attempt ((Run.pure (test a x.1 y.1)).pay .test) fun _ =>
    (Run.pure (some (x.2+y.2))).pay .add

def row (B : Split → Key → Run Cost) (a : Split) (x : Priced) :=
  (activeKeys (B a)).bind fun ys => Run.winner ys (value a x)

def block (A : Key → Run Cost) (B : Split → Key → Run Cost) (a : Split) :=
  (activeKeys A).bind fun xs => Run.winner xs (row B a)

def select (A : Key → Run Cost) (B : Split → Key → Run Cost) (n : Nat) :
    Run (Option (Split × Priced × Priced)) :=
  (Run.seek (block A B) n splits).bind fun
    | none => Run.pure none
    | some a =>
      ((activeKeys A).bind (Run.seek (row B a) n)).bind fun
        | none => Run.pure none
        | some x =>
          ((activeKeys (B a)).bind (Run.seek (value a x) n)).map
            (Option.map (fun y => (a,x,y)))

def price (a : Split) (x y : Priced) : Cost :=
  if test a x.1 y.1 then some (x.2+y.2) else none

theorem value_out (a : Split) (x y : Priced) : (value a x y).out = price a x y := by
  simp only [value,Run.attempt_out,Run.pay_out,Run.pure_out,price]
  rfl

theorem select_out (A : Key → Run Cost) (B : Split → Key → Run Cost)
    (X : Key → Cost) (Y : Split → Key → Cost) (f : ∀ i, (A i).out = X i)
    (g : ∀ a i, (B a i).out = Y a i) (h : sparse X Y = some n) :
    let z := winner X Y h
    (select A B n).out = some (z.a,(z.x,z.i),(z.y,z.j)) := by
  have lg : (activeKeys A).out = active X := by simp only [active_out,f]
  have rg (a) : (activeKeys (B a)).out = active (Y a) := by simp only [active_out,g]
  let r := fun a x => best (active (Y a)) (price a x)
  let c := fun a => best (active X) (r a)
  have ro (a x) : (row B a x).out = r a x := by
    simp only [row,Run.bind_out,rg,Run.winner_out,value_out,r]
  have co (a) : (block A B a).out = c a := by
    simp only [block,Run.bind_out,lg,Run.winner_out,ro,c]
  let a := Recover.argmin splits c h
  let x := Recover.argmin (active X) (r a.val) a.property.2
  have first := Run.seek_argmin (block A B) c co splits h
  have second := Run.seek_argmin (row B a.val) (r a.val) (ro _) (active X) a.property.2
  have third := Run.seek_argmin (value a.val x.val) (price a.val x.val) (value_out _ _)
    (active (Y a.val)) x.property.2
  rw [select,Run.bind_out,first]
  simp only [Run.bind_out,lg]
  rw [second]
  simp only [Run.map_out,Run.bind_out,rg]
  rw [third]
  rfl

def activeLimit (i : Nat) := keys.length * i + keys.length
def rowLimit (j : Nat) := activeLimit j + keys.length*(1+1+2)
def blockLimit (i j : Nat) := activeLimit i + keys.length*(rowLimit j + 2)
def selectLimit (i j : Nat) := splits.length * (blockLimit i j + 1) +
  ((activeLimit i + keys.length*(rowLimit j + 1)) + (activeLimit j + keys.length*(1+1+1)))

theorem value_bound (a : Split) (x y : Priced) : (value a x y).Limited (1+1) :=
  ((Run.free _).pay .test).attempt ((Run.free _).pay .add)

theorem select_bound {A : Key → Run Cost} {B : Split → Key → Run Cost} {i j : Nat}
    (f : ∀ k, (A k).Limited i) (g : ∀ a k, (B a k).Limited j) :
    (select A B n).Limited (selectLimit i j) := by
  have ro (a x) : (row B a x).Limited (rowLimit j) :=
    Run.Limited.bind (active_bound (g a))
      (Run.limited_winner (fun y _ => value_bound a x y) (active_size _))
  have co (a) : (block A B a).Limited (blockLimit i j) :=
    Run.Limited.bind (active_bound f)
      (Run.limited_winner (fun x _ => ro a x) (active_size _))
  unfold select selectLimit
  apply Run.Limited.bind (Run.limited_seek (fun a _ => co a) (Nat.le_refl _))
  split
  · exact (Run.free _).weaken (Nat.zero_le _)
  next a _ =>
    apply Run.Limited.bind
    · exact Run.Limited.bind (active_bound f)
        (Run.limited_seek (fun x _ => ro a x) (active_size _))
    split
    · exact (Run.free _).weaken (Nat.zero_le _)
    next x _ =>
      apply Run.Limited.map
      exact Run.Limited.bind (active_bound (g a))
        (Run.limited_seek (fun y _ => value_bound a x y) (active_size _))

end ConvexOrthogonal.SPQR.Meter.Closing
