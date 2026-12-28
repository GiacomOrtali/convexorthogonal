import ConvexOrthogonal.SeriesParallel.ArrayLookup

/-!
§4.5 le:all-tables. Materialization of both exact and dominance rows.
The dominance mode runs a separate scan for every retained query and
can evaluate the local cost repeatedly on a single state.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} [DecidableEq D] {u v : PoleSpec D}

def relax (f : State u v → Run Cost) (q : State u v) :=
  (Run.winner (Enumeration.all u v) fun t =>
    (if t.DominatesState q then f t else Run.pure none).pay .dominate).pay .enumerate

theorem relax_out (f : State u v → Run Cost) (q : State u v) :
    (relax f q).out = Enumeration.relax (fun t => (f t).out) q := by
  rw [relax,Run.pay_out,Run.winner_out]
  unfold Enumeration.relax Table.scan best
  congr 2
  funext t
  rw [Run.pay_out]
  split <;> rfl

def relaxLimit (k : Nat) := StateCode.bound * (k+1+2) + 1

theorem relax_bound {f : State u v → Run Cost} {k : Nat}
    (h : ∀ t, (f t).Limited k) (q : State u v) : (relax f q).Limited (relaxLimit k) := by
  unfold relax relaxLimit
  apply Run.Limited.pay
  apply Run.limited_winner _ (Enumeration.length_bound ..)
  intro x _
  apply Run.Limited.pay
  split
  · exact h x
  · exact (Run.free _).weaken (Nat.zero_le _)

def rows (mode : Bool) (f : State u v → Run Cost) : Run (Rows u v) :=
  let keys := Enumeration.all u v
  let chosen := keys.filter (Rows.keep mode)
  let eval := if mode then relax f else f
  let data := Run.each chosen (fun t => (eval t).map (t,·))
  ((data.pay .row chosen.length).pay .keep keys.length).pay .enumerate

theorem rows_out (mode : Bool) (f : State u v → Run Cost) :
    (rows mode f).out = Rows.write mode
      (if mode then Enumeration.relax (fun t => (f t).out) else fun t => (f t).out) := by
  cases mode <;> simp only [rows,Run.pay_out,Run.each_out,Run.map_out,
    Bool.false_eq_true,↓reduceIte,relax_out,Rows.write]

def rowsLimit (k : Nat) :=
  StateCode.bound * (relaxLimit k + k) + StateCode.bound + StateCode.bound + 1

theorem rows_bound {f : State u v → Run Cost} {k : Nat}
    (h : ∀ t, (f t).Limited k) (mode : Bool) : (rows mode f).Limited (rowsLimit k) := by
  have lng := Enumeration.length_bound u v
  have chosen := Nat.le_trans (List.length_filter_le (Rows.keep mode) _) lng
  let eval := if mode then relax f else f
  have cost (t : State u v) : (eval t).Limited (relaxLimit k + k) := by
    unfold eval
    split
    · exact (relax_bound h _).weaken (Nat.le_add_right _ _)
    · exact (h _).weaken (Nat.le_add_left _ _)
  have bd := Run.limited_each (xs:=(Enumeration.all u v).filter (Rows.keep mode))
    (fun t _ => (cost t).map (t,·))
  exact (((bd.pay .row _).pay .keep _).pay .enumerate).weaken
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ chosen) chosen) lng) (Nat.le_refl _))

theorem rows_size (mode : Bool) (f : State u v → Run Cost) :
    (rows mode f).out.length ≤ StateCode.bound := by
  rw [rows_out]
  exact Rows.size _ _

end ConvexOrthogonal.SPQR.Meter
