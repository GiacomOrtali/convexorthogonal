import ConvexOrthogonal.SeriesParallel.ArrayLookup
import ConvexOrthogonal.SeriesParallel.Select

/-!
§4.5 th:28. A second scan recovers a minimizing choice without
storing predecessor pointers. The scan stops on the first tie.
Its counted output agrees with the constructive selector used for
the root trial and the internal minimizing tuples.
-/
namespace ConvexOrthogonal.SPQR.Meter.Run
open Plane.Removal Table
variable {A B : Type} {n i j k a b : Nat}

def seek (f : A → Run Cost) (n : Nat) : List A → Run (Option A)
  | [] => pure none
  | x :: xs =>
    ((f x).pay .compare).bind fun y =>
      if y = some n then pure (some x) else seek f n xs

theorem seek_pick (f : A → Run Cost) (g : A → Cost) (hf : ∀ x, (f x).out = g x)
    (xs : List A) (h : ∃ x ∈ xs, g x = some n) :
    (seek f n xs).out = some (Recover.pick xs (fun x => g x = some n) h).val := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [seek,bind_out,pay_out,hf,Recover.pick]
    split
    · rfl
    · apply ih

theorem seek_argmin (f : A → Run Cost) (g : A → Cost) (hf : ∀ x, (f x).out = g x)
    (xs : List A) (h : best xs g = some n) :
    (seek f n xs).out = some (Recover.argmin xs g h).val :=
  seek_pick f g hf xs (Recover.memBest h)

theorem limited_seek {f : A → Run Cost} {xs : List A}
    (h : ∀ x ∈ xs, (f x).Limited k) (sz : xs.length ≤ i) :
    (seek f n xs).Limited (i*(k+1)) := by
  apply Limited.weaken _ (Nat.mul_le_mul_right _ sz)
  clear sz
  induction xs with
  | nil => exact (free _).weaken (Nat.zero_le _)
  | cons x xs ih =>
    rw [seek,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Limited.bind ((h x List.mem_cons_self).pay .compare)
    split
    · exact (free _).weaken (Nat.zero_le _)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

def tuple (xs : List A) (ys : List B) (test : A → B → Run Bool)
    (X : A → Run Cost) (Y : B → Run Cost) (n : Nat) : Run (Option (A × B)) :=
  let score := fun x y => attempt (test x y) fun _ => plus (X x) (Y y)
  (seek (fun x => winner ys (score x)) n xs).bind fun
    | none => pure none
    | some x => (seek (score x) n ys).bind fun
      | none => pure none
      | some y => both (fun _ _ => some (x,y)) (X x) (Y y)

theorem tuple_out (xs : List A) (ys : List B) (test : A → B → Run Bool)
    (X : A → Run Cost) (Y : B → Run Cost)
    (t : A → B → Bool) (x : A → Cost) (y : B → Cost)
    (ht : ∀ a b, (test a b).out = t a b)
    (hx : ∀ a, (X a).out = x a) (hy : ∀ b, (Y b).out = y b)
    (h : Table.join xs ys t x y = some n) :
    let p := Recover.pair xs ys t x y h
    (tuple xs ys test X Y n).out = some (p.x,p.y) := by
  let f := fun a b => attempt (test a b) fun _ => plus (X a) (Y b)
  let g := fun a b => if t a b then sumCost (x a) (y b) else none
  have one (a b) : (f a b).out = g a b := by simp [f,g,ht,hx,hy]
  have line (a) : (winner ys (f a)).out = best ys (g a) := by
    simp only [winner_out,one]
  let z := Recover.argmin xs (fun a => best ys (g a)) h
  have left := seek_argmin (fun a => winner ys (f a)) (fun a => best ys (g a)) line xs h
  have right := seek_argmin (f z.val) (g z.val) (one z.val) ys z.property.2
  rw [tuple,bind_out,left]
  simp only [bind_out]
  rw [right]
  rfl

def tupleLimit (i j k a b : Nat) :=
  i*(j*(k+(a+b+1)+2)+1) + (j*(k+(a+b+1)+1) + (a+b))

theorem limited_tuple {xs : List A} {ys : List B} {test : A → B → Run Bool}
    {X : A → Run Cost} {Y : B → Run Cost} (h : xs.length ≤ i) (g : ys.length ≤ j)
    (t : ∀ x y, (test x y).Limited k) (u : ∀ x, (X x).Limited a) (v : ∀ y, (Y y).Limited b) :
    (tuple xs ys test X Y n).Limited (tupleLimit i j k a b) := by
  have score (x y) := Limited.attempt (t x y)
    (x:=fun _ => plus (X x) (Y y)) ((u x).plus (v y))
  unfold tuple tupleLimit
  apply Limited.bind
  · exact limited_seek (fun x _ => limited_winner (fun y _ => score x y) g) h
  split
  · exact (free _).weaken (Nat.zero_le _)
  next x _ =>
    apply Limited.bind (limited_seek (fun y _ => score x y) g)
    split
    · exact (free _).weaken (Nat.zero_le _)
    next y _ => exact Limited.both _ (u x) (v y)

end ConvexOrthogonal.SPQR.Meter.Run
