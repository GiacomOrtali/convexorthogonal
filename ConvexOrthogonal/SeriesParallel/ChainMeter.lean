import ConvexOrthogonal.SeriesParallel.ArrayOrders

/-! §4.2 le:23. Direct scan for any number of internal vertices.
The alphabet, length bound and number of words are constant. The
only arithmetic involving the input length is word subtraction. -/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} {u v : PoleSpec D}

def chainScan (n : Nat) (q : State u v) :=
  Run.winner (Chain.words 7) fun w =>
    ((Run.pure (if Chain.Accepts 4 q w then some (w.length - n) else none)).pay
      .test).pay .add

private theorem offers (n : Nat) (q : State u v) (xs : List Word) :
    xs.filterMap (fun w => if Chain.Accepts 4 q w then some (w.length - n) else none) =
      (xs.filter (fun w => decide (Chain.Accepts 4 q w))).map (fun w => w.length - n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filter_cons,ih]
    by_cases ok : Chain.Accepts 4 q x <;> simp [ok]

theorem chainScan_out (n : Nat) (q : State u v) :
    (chainScan n q).out = Chain.entry 4 n q := by
  simp only [chainScan,Run.winner_out,Run.pay_out,Run.pure_out,best,offers]
  rfl

theorem chainScan_bound (n : Nat) (q : State u v) :
    (chainScan n q).Limited (255*(2+2)) := by
  have le : (Chain.words 7).length ≤ 255 := by
    have := Chain.words_count 7
    norm_num at this
    omega
  exact Run.limited_winner (fun _ _ => ((Run.free _).pay .test).pay .add) le

theorem le_23_time (n : Nat) (q : State u v) (hu : u.inside.length = 1)
    (hv : v.inside.length = 1) :
    (chainScan n q).Limited 1020 ∧
    ((chainScan n q).out = none ↔ ¬∃ a, Chain.Realizes 4 n q a) ∧
    (∀ c, (chainScan n q).out = some c ↔
      (∃ a, Chain.Realizes 4 n q a ∧ a.cost = c) ∧
      (∀ a, Chain.Realizes 4 n q a → c ≤ a.cost)) := by
  refine ⟨chainScan_bound _ _,?_⟩
  rw [chainScan_out]
  exact ⟨Chain.entry_none hu hv,fun _ => Chain.entry_some hu hv⟩

end ConvexOrthogonal.SPQR.Meter

