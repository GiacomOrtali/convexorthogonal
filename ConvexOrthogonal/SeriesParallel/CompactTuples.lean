import ConvexOrthogonal.SeriesParallel.CompactSelect
import ConvexOrthogonal.SeriesParallel.ArrayLocal

/-!
§4.5 th:28. Instantiate the minimizing tuple selector for the
two-child and three-child scans. In the latter, allow the two
additional reads needed to split the selected pair price.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} [DecidableEq D] {u v ua va ub vb uc vc : PoleSpec D}
    {n : Nat}

def twoChoices (A : Rows ua va) (B : Rows ub vb)
    (t : State ua va → State ub vb → Run Bool) (n : Nat) :=
  (Run.tuple (Enumeration.all ua va) (Enumeration.all ub vb) t (read A) (read B) n).pay .enumerate 2

def twoLimit := Run.tupleLimit StateCode.bound StateCode.bound 10 readLimit readLimit + 2

theorem twoChoices_bound {A : Rows ua va} {B : Rows ub vb}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound)
    {t : State ua va → State ub vb → Run Bool} (k : ∀ x y, (t x y).Limited 10) :
    (twoChoices A B t n).Limited twoLimit :=
  (Run.limited_tuple (Enumeration.length_bound ..) (Enumeration.length_bound ..)
    k (read_bound h) (read_bound g)).pay .enumerate 2

theorem twoChoices_out (A : Rows ua va) (B : Rows ub vb)
    (t : State ua va → State ub vb → Run Bool)
    (test : State ua va → State ub vb → Bool)
    (eq : ∀ x y, (t x y).out = test x y)
    (h : Table.join (Enumeration.all ua va) (Enumeration.all ub vb)
      test (Rows.read A) (Rows.read B) = some n) :
    let p := Recover.pair (Enumeration.all ua va) (Enumeration.all ub vb)
      test (Rows.read A) (Rows.read B) h
    (twoChoices A B t n).out = some (p.x,p.y) :=
  Run.tuple_out _ _ t (read A) (read B) _ _ _ eq (read_out A) (read_out B) h

def cartesian (ua va ub vb : PoleSpec D) :=
  (Enumeration.all ua va).flatMap fun x => (Enumeration.all ub vb).map (x,·)

theorem product_bound : (cartesian ua va ub vb).length ≤ StateCode.bound*StateCode.bound := by
  have product {X Y : Type} (xs : List X) (ys : List Y) :
      (xs.flatMap fun x => ys.map (x,·)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [cartesian,product]
  exact Nat.mul_le_mul (Enumeration.length_bound ..) (Enumeration.length_bound ..)

def threeChoices (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc) (s : State u v) (n : Nat) :=
  let xy := cartesian ua va ub vb
  let t := Run.tuple xy (Enumeration.all uc vc)
    (fun p z => (Run.pure (Triple.test s p.1 p.2 z)).pay .test)
    (fun p => Run.plus (read A p.1) (read B p.2)) (read C) n
  let p := (t.pay .product xy.length).pay .enumerate (2+(Enumeration.all ua va).length)
  p.bind fun
    | none => Run.pure none
    | some (z,w) => Run.both (fun _ _ => some (z,w)) (read A z.1) (read B z.2)

def threeLimit :=
  Run.tupleLimit (StateCode.bound * StateCode.bound) StateCode.bound 1
    (readLimit + readLimit + 1) readLimit +
    StateCode.bound * StateCode.bound + (2 + StateCode.bound) + (readLimit+readLimit)

theorem threeChoices_bound {A : Rows ua va} {B : Rows ub vb} {C : Rows uc vc}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound)
    (k : C.length ≤ StateCode.bound) (s : State u v) :
    (threeChoices A B C s n).Limited threeLimit := by
  have test (p : State ua va × State ub vb) (z : State uc vc) :=
    (Run.free (Triple.test s p.1 p.2 z)).pay .test
  have prices (p : State ua va × State ub vb) :=
    (read_bound h p.1).plus (read_bound g p.2)
  have bd := Run.limited_tuple (n:=n) product_bound (Enumeration.length_bound uc vc)
    test prices (read_bound k)
  unfold threeChoices threeLimit
  apply Run.Limited.bind
  · exact ((bd.pay .product _).pay .enumerate _).weaken
      (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) product_bound)
        (Nat.add_le_add (Nat.le_refl _) (Enumeration.length_bound ua va)))
  split
  · exact (Run.free _).weaken (Nat.zero_le _)
  · exact Run.Limited.both _ (read_bound h _) (read_bound g _)

theorem threeChoices_out (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc)
    (s : State u v)
    (h : Triple.compute (Rows.read A) (Rows.read B) (Rows.read C) s = some n) :
    let p := Recover.pair (cartesian ua va ub vb) (Enumeration.all uc vc)
      (fun p z => Triple.test s p.1 p.2 z) (Table.paired (Rows.read A) (Rows.read B))
      (Rows.read C) h
    (threeChoices A B C s n).out = some (p.x,p.y) := by
  have e := Run.tuple_out (cartesian ua va ub vb) (Enumeration.all uc vc)
    (fun p z => (Run.pure (Triple.test s p.1 p.2 z)).pay .test)
    (fun p => Run.plus (read A p.1) (read B p.2)) (read C)
    (fun p z => Triple.test s p.1 p.2 z) (Table.paired (Rows.read A) (Rows.read B))
    (Rows.read C) (fun _ _ => rfl)
    (fun p => by simp [Table.paired]) (read_out C) h
  rw [threeChoices,Run.bind_out,Run.pay_out,Run.pay_out,e]
  rfl

end ConvexOrthogonal.SPQR.Meter
