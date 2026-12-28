import ConvexOrthogonal.SeriesParallel.ArrayMeter

/-! §§4.2–4.5. Scanning a row list stops at its first matching key.
Both child lookups are charged exactly when a local tuple passes its
acceptance test. The sum is formed only for two finite prices. -/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
namespace Run
variable {A B C : Type}

@[simp] theorem pure_out (x : A) : (pure x).out = x := rfl
@[simp] theorem pay_out (x : Run A) (e : Event) (n) : (x.pay e n).out = x.out := rfl
@[simp] theorem map_out (f : A → B) (x : Run A) : (x.map f).out = f x.out := rfl
@[simp] theorem bind_out (x : Run A) (f : A → Run B) : (x.bind f).out = (f x.out).out := rfl
@[simp] theorem both_out (f : A → B → C) (x : Run A) (y : Run B) :
    (both f x y).out = f x.out y.out := rfl

variable {a b k : Nat} {x y : Run Cost}

def plus (x y : Run Cost) :=
  (both sumCost x y).pay .add (if x.out.isSome && y.out.isSome then 1 else 0)

@[simp] theorem plus_out (x y : Run Cost) : (plus x y).out = sumCost x.out y.out := rfl

theorem Limited.plus (h : x.Limited a) (g : y.Limited b) :
    (Run.plus x y).Limited (a+b+1) :=
  ((Limited.both sumCost h g).pay .add _).weaken (by split <;> omega)

def attempt (t : Run Bool) (x : Unit → Run Cost) :=
  t.bind fun b => if b then x () else pure none

@[simp] theorem attempt_out (t : Run Bool) (x : Unit → Run Cost) :
    (attempt t x).out = if t.out then (x ()).out else none := by
  rw [attempt,bind_out]
  split <;> rfl

theorem Limited.attempt {t : Run Bool} {x : Unit → Run Cost}
    (h : t.Limited k) (v : (x ()).Limited a) :
    (Run.attempt t x).Limited (k+a) := by
  apply Limited.bind h
  split
  · exact v
  · exact (free _).weaken (Nat.zero_le _)

def join (xs : List A) (ys : List B) (test : A → B → Run Bool)
    (X : A → Run Cost) (Y : B → Run Cost) : Run Cost :=
  winner xs fun x => winner ys fun y => attempt (test x y) fun _ => plus (X x) (Y y)

@[simp] theorem join_out (xs : List A) (ys : List B) (test : A → B → Run Bool)
    (X : A → Run Cost) (Y : B → Run Cost) :
    (join xs ys test X Y).out = Table.join xs ys (fun x y => (test x y).out)
      (fun x => (X x).out) (fun y => (Y y).out) := by
  simp only [join,winner_out,attempt_out,plus_out,Table.join]

def joinLimit (i j k a b : Nat) := i * (j * (k + (a+b+1) + 2) + 2)

theorem limited_join {i j : Nat} {xs : List A} {ys : List B} {test : A → B → Run Bool}
    {X : A → Run Cost} {Y : B → Run Cost} (h : xs.length ≤ i) (g : ys.length ≤ j)
    (t : ∀ x y, (test x y).Limited k) (u : ∀ x, (X x).Limited a) (v : ∀ y, (Y y).Limited b) :
    (join xs ys test X Y).Limited (joinLimit i j k a b) := by
  apply limited_winner _ h
  intro x _
  apply limited_winner _ g
  intro y _
  exact (t x y).attempt ((u x).plus (v y))

end Run
variable {D : Type} [DecidableEq D] {u v : PoleSpec D}

def lookup (q : State u v) : Rows u v → Run Cost
  | [] => Run.pure none
  | (x,c) :: xs => (if q = x then Run.pure c else lookup q xs).pay .probe

@[simp] theorem lookup_out (q : State u v) (r : Rows u v) :
    (lookup q r).out = Rows.read r q := by
  induction r with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,c⟩ := p
    rw [lookup,Rows.read,Run.pay_out]
    split <;> simp [ih]

theorem lookup_count (q : State u v) (r : Rows u v) :
    (lookup q r).Limited r.length := by
  induction r with
  | nil => exact Run.free _
  | cons p xs ih =>
    obtain ⟨x,c⟩ := p
    rw [lookup,List.length_cons]
    apply Run.Limited.pay
    split
    · exact (Run.free _).weaken (Nat.zero_le _)
    · exact ih

def read (r : Rows u v) (q : State u v) : Run Cost := (lookup q r).pay .query

@[simp] theorem read_out (r : Rows u v) (q : State u v) : (read r q).out = Rows.read r q :=
  lookup_out q r

def readLimit := StateCode.bound + 1

theorem read_bound {r : Rows u v} (h : r.length ≤ StateCode.bound) (q : State u v) :
    (read r q).Limited readLimit :=
  ((lookup_count q r).weaken h).pay .query

end ConvexOrthogonal.SPQR.Meter
