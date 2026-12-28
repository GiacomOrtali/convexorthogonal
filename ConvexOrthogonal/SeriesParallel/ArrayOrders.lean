import ConvexOrthogonal.SeriesParallel.ArrayLocal

/-! §§4.2–4.3. All orders and the base case of a single real edge. -/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} [DecidableEq D] {u v w w' ua va ub vb uc vc : PoleSpec D}

def orders (xs : List (Run Cost)) : Run Cost := Run.winner xs id

theorem orders_out (xs : List (Run Cost)) :
    (orders xs).out = best (xs.map Run.out) id := by
  rw [orders,Run.winner_out]
  simp [best]

def both (A : Rows ua va) (B : Rows ub vb) (s : State u v) :=
  orders [pair A B (pTest s),pair B A (pTest s)]

def six (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc) (s : State u v) :=
  orders [triple A B C s,triple A C B s,triple B A C s,triple B C A s,
    triple C A B s,triple C B A s]

def bothLimit := 2 * (pairLimit+2)
def sixLimit := 6 * (tripleLimit+2)

theorem both_bound {A : Rows ua va} {B : Rows ub vb}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound) (s : State u v) :
    (both A B s).Limited bothLimit := by
  apply Run.limited_winner _ (Nat.le_refl 2)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact pair_bound h g (fun _ _ => tests_bound _)
  · exact pair_bound g h (fun _ _ => tests_bound _)

theorem six_bound {A : Rows ua va} {B : Rows ub vb} {C : Rows uc vc}
    (h : A.length ≤ StateCode.bound) (g : B.length ≤ StateCode.bound)
    (k : C.length ≤ StateCode.bound) (s : State u v) :
    (six A B C s).Limited sixLimit := by
  apply Run.limited_winner _ (Nat.le_refl 6)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact triple_bound h g k s
  · exact triple_bound h k g s
  · exact triple_bound g h k s
  · exact triple_bound g k h s
  · exact triple_bound k h g s
  · exact triple_bound k g h s

@[simp] theorem both_out (A : Rows ua va) (B : Rows ub vb) (s : State u v) :
    (both A B s).out = Parallel.bothOrders (Rows.read A) (Rows.read B) s := by
  simp only [both,orders_out,List.map_cons,List.map_nil,parallel_out,Parallel.bothOrders]

@[simp] theorem six_out (A : Rows ua va) (B : Rows ub vb) (C : Rows uc vc) (s : State u v) :
    (six A B C s).out = Triple.sixOrders (Rows.read A) (Rows.read B) (Rows.read C) s := by
  simp only [six,orders_out,List.map_cons,List.map_nil,triple_out,Triple.sixOrders]

def real (mode : Bool) (q : State u v) :=
  let k := if mode then 3 else 4
  Run.winner (Chain.words (k+3)) fun w =>
    (Run.pure (if Chain.Accepts k q w then some (w.length - 0) else none)).pay .test

omit [DecidableEq D] in
theorem real_bound (mode : Bool) (q : State u v) : (real mode q).Limited (255*(1+2)) := by
  let k := if mode then 3 else 4
  have le : (Chain.words (k+3)).length ≤ 255 := by
    have := Chain.words_count (k+3)
    cases mode <;> simp [k] at this ⊢ <;> omega
  exact Run.limited_winner (fun _ _ => (Run.free _).pay .test) le

omit [DecidableEq D] in
private theorem prices (k : Nat) (q : State u v) (xs : List Word) :
    xs.filterMap (fun w => if Chain.Accepts k q w then some (w.length - 0) else none) =
      (xs.filter (fun w => decide (Chain.Accepts k q w))).map (fun w => w.length - 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filter_cons,ih]
    by_cases ok : Chain.Accepts k q x <;> simp [ok]

omit [DecidableEq D] in
@[simp] theorem real_out (mode : Bool) (q : State u v) :
    (real mode q).out = Chain.entry (if mode then 3 else 4) 0 q := by
  simp only [real,Run.winner_out,Run.pay_out,Run.pure_out,best,prices]
  rfl

end ConvexOrthogonal.SPQR.Meter
