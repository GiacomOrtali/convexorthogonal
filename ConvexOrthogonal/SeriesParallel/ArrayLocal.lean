import ConvexOrthogonal.SeriesParallel.ArrayLookup

/-!
§§4.2–4.3. Local costs for one fixed parent entry and child order.
A sector search stops on its first success. The triple product is
materialized as in Triple.compute. An enumeration event calls
Enumeration.all at one pair of poles.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table Join
variable {D : Type} [DecidableEq D] {u v w w' ua va ub vb uc vc : PoleSpec D}

def tests (f : Turn → Turn → Bool) : Run Bool :=
  (Run.any (fun a => Run.any (fun b => (Run.pure (f a b)).pay .sector) turns) turns).pay .test

theorem tests_out (f : Turn → Turn → Bool) :
    (tests f).out = turns.any (fun a => turns.any (fun b => f a b)) := by
  simp only [tests,Run.pay_out,Run.any_out,Run.pure_out]

theorem tests_bound (f : Turn → Turn → Bool) : (tests f).Limited 10 := by
  exact (Run.limited_any (xs:=turns) (fun a => Run.limited_any (xs:=turns)
    (fun b => (Run.free (f a b)).pay .sector))).pay .test

def sTest (s : State u v) (x : State u w) (y : State w' v) :=
  tests (Series.check x y s)

def pTest (s : State u v) (x : State ua va) (y : State ub vb) :=
  tests fun tu tv => decide
    (y.portU.Parallel x.portU s.portU tu ∧ x.portV.Parallel y.portV s.portV tv ∧
     x.kind.left = s.kind.left ∧ x.kind.right = .I ∧ y.kind.left = .I ∧ y.kind.right = s.kind.right ∧
     x.L = s.L ∧ y.R = s.R ∧ acceptFace .I (readFace .I x.R tv y.L tu) = true)

def pair (A : Rows ua va) (B : Rows ub vb)
    (t : State ua va → State ub vb → Run Bool) :=
  (Run.join (Enumeration.all ua va) (Enumeration.all ub vb) t (read A) (read B)).pay .enumerate 2

def pairLimit := Run.joinLimit StateCode.bound StateCode.bound 10 readLimit readLimit + 2

theorem pair_bound {A : Rows ua va} {B : Rows ub vb}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound)
    {t : State ua va → State ub vb → Run Bool} (k : ∀ x y, (t x y).Limited 10) :
    (pair A B t).Limited pairLimit :=
  (Run.limited_join (Enumeration.length_bound ..) (Enumeration.length_bound ..)
    k (read_bound h) (read_bound g)).pay .enumerate 2

@[simp] theorem series_out (A : Rows u w) (B : Rows w' v) (s : State u v) :
    (pair A B (sTest s)).out = Enumeration.series (Rows.read A) (Rows.read B) s := by
  simp only [pair,sTest,Run.pay_out,Run.join_out,read_out,tests_out]
  rfl

@[simp] theorem parallel_out (A : Rows ua va) (B : Rows ub vb) (s : State u v) :
    (pair A B (pTest s)).out = Parallel.compute (Rows.read A) (Rows.read B) s := by
  simp only [pair,pTest,Run.pay_out,Run.join_out,read_out,tests_out]
  rfl

private theorem product_size {X Y : Type} (xs : List X) (ys : List Y) :
    (xs.flatMap fun x => ys.map (x,·)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def triple (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc) (s : State u v) :=
  let xs := Enumeration.all ua va
  let xy := xs.flatMap fun x => (Enumeration.all ub vb).map (x,·)
  let t := Run.join xy (Enumeration.all uc vc)
    (fun p z => (Run.pure (Triple.test s p.1 p.2 z)).pay .test)
    (fun p => Run.plus (read A p.1) (read B p.2)) (read C)
  (t.pay .product xy.length).pay .enumerate (2 + xs.length)

def tripleLimit :=
  Run.joinLimit (StateCode.bound * StateCode.bound) StateCode.bound 1
    (readLimit + readLimit + 1) readLimit +
    StateCode.bound * StateCode.bound + (2 + StateCode.bound)

theorem triple_bound {A : Rows ua va} {B : Rows ub vb} {C : Rows uc vc}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound)
    (k : C.length ≤ StateCode.bound) (s : State u v) :
    (triple A B C s).Limited tripleLimit := by
  have size := Nat.mul_le_mul (Enumeration.length_bound ua va) (Enumeration.length_bound ub vb)
  rw [← product_size] at size
  have test (p : State ua va × State ub vb) (z : State uc vc) :=
    (Run.free (Triple.test s p.1 p.2 z)).pay .test
  have prices (p : State ua va × State ub vb) :=
    (read_bound h p.1).plus (read_bound g p.2)
  have bd := Run.limited_join size (Enumeration.length_bound uc vc) test prices (read_bound k)
  exact ((bd.pay .product _).pay .enumerate _).weaken
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) size)
      (Nat.add_le_add (Nat.le_refl _) (Enumeration.length_bound ua va)))

@[simp] theorem triple_out (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc) (s : State u v) :
    (triple A B C s).out = Triple.compute (Rows.read A) (Rows.read B) (Rows.read C) s := by
  simp only [triple,Run.pay_out,Run.join_out,read_out,Run.pure_out,Run.plus_out]
  rfl

end ConvexOrthogonal.SPQR.Meter
