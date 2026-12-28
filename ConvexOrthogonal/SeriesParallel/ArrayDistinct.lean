import ConvexOrthogonal.SeriesParallel.ArrayLookup

/-!
§4.1 le:20. The size of an enumeration before eliminating duplicates
also matters. First analyze the accumulator loop of List.eraseDups.
The probe counter charges only comparisons up to the first success.
-/
namespace ConvexOrthogonal.SPQR.Meter.EnumerationCost

variable {A : Type}

def loop (r : A → A → Bool) : List A → List A → Run (List A)
  | [], seen => Run.pure seen.reverse
  | x :: xs, seen =>
    (Run.any (fun y => (Run.pure (r x y)).pay .probe) seen).bind fun b =>
      if b then loop r xs seen else loop r xs (x::seen)

theorem loop_out (r : A → A → Bool) (xs seen : List A) :
    (loop r xs seen).out = List.eraseDupsBy.loop r xs seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [loop,List.eraseDupsBy.loop,Run.bind_out,Run.any_out]
    simp only [Run.pay_out,Run.pure_out]
    by_cases h : seen.any (r x) = true
    · simp [h,ih]
    · have h' := Bool.eq_false_iff.mpr h
      simp [h',ih]

theorem loop_size (r : A → A → Bool) (xs seen : List A) :
    (loop r xs seen).out.length ≤ xs.length + seen.length := by
  induction xs generalizing seen with
  | nil => simp [loop]
  | cons x xs ih =>
    rw [loop,Run.bind_out,List.length_cons]
    split
    · exact Nat.le_trans (ih seen) (by omega)
    · exact Nat.le_trans (ih (x::seen)) (by simp; omega)

theorem loop_bound (r : A → A → Bool) (xs seen : List A) {m : Nat}
    (cap : xs.length + seen.length ≤ m) : (loop r xs seen).Limited (xs.length*m) := by
  induction xs generalizing seen with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Run.free _
  | cons x xs ih =>
    rw [List.length_cons] at cap
    rw [loop,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    apply Run.Limited.bind
    · exact (Run.limited_any (xs:=seen)
        (fun y => (Run.free (r x y)).pay .probe)).weaken (by simp; omega)
    split
    · exact ih seen (by omega)
    · exact ih (x::seen) (by rw [List.length_cons]; omega)

def distinct [BEq A] (xs : List A) := loop (· == ·) xs []

theorem distinct_out [BEq A] (xs : List A) : (distinct xs).out = xs.eraseDups :=
  loop_out ..

theorem distinct_bound [BEq A] (xs : List A) :
    (distinct xs).Limited (xs.length*xs.length) ∧ xs.eraseDups.length ≤ xs.length := by
  rw [← distinct_out]
  exact ⟨loop_bound _ _ _ (by simp),loop_size _ _ _⟩

end ConvexOrthogonal.SPQR.Meter.EnumerationCost
