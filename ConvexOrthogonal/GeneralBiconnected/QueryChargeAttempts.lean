import ConvexOrthogonal.GeneralBiconnected.ROutputs

/-!
§§5.5–5.6. Count all branches before the filters. Count the
recursion generating subsets of at most three elements, the attempts
to build a pattern, every port tuple before its consistency test,
every retained tuple before collecting its prices, and every
assignment before consulting child values.
-/
namespace ConvexOrthogonal.MessageBounds
variable {J : Type} [DecidableEq J]

def choiceVisits : Nat → List J → Nat
  | 0,_ => 1
  | _+1,[] => 1
  | k+1,_ :: xs => 1 + choiceVisits k xs + choiceVisits (k+1) xs +
    8 * (upTo k xs).length

theorem choice_visits (k : Nat) (xs : List J) :
    choiceVisits k xs + 1 ≤ (2 + 8*k)*(upTo k xs).length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [choiceVisits,upTo]
  | cons x xs ih =>
    cases k with
    | zero => simp [choiceVisits,upTo]
    | succ k =>
      rw [choiceVisits,upTo,List.length_append,List.length_map,Nat.mul_add]
      have h := ih k
      have j := ih (k+1)
      rw [show 2 + 8*(k+1) = (2+8*k) + 8 by omega,Nat.add_mul]
      rw [show 2 + 8*(k+1) = (2+8*k) + 8 by omega] at j
      omega

end ConvexOrthogonal.MessageBounds

namespace ConvexOrthogonal.SPQR.Mixed
open Oracle MessageBounds
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} [DecidableEq E]

def Pattern.beforeKeep (p : Pattern J L d q) :=
  let _ := p.shape.eq
  (p.shape.layout.settings p.used).length

def Batch.beforeKeep (B : Batch J L d q) := (B.list.map (fun i => (B.pattern i).beforeKeep)).sum

theorem Batch.beforeKeep_le (B : Batch J L d q) (h : B.Nine) :
    B.beforeKeep ≤ B.list.length * ((4^16)^9) := by
  have aux (xs : List B.I) (hx : xs ⊆ B.list) :
      (xs.map (fun i => (B.pattern i).beforeKeep)).sum ≤ xs.length * ((4^16)^9) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      refine Nat.add_le_add (ih (fun _ m => hx (List.mem_cons_of_mem _ m))) ?_
      let _ := (B.pattern i).shape.eq
      exact (Layout.settings_bound (B.pattern i).used).trans
        (Nat.pow_le_pow_right (by decide) (h _ (hx List.mem_cons_self)))
  exact aux _ (fun _ m => m)

namespace Schemes
variable [DecidableEq J] (S : Schemes J L d q)

def beforeCreate (b : Bool) :=
  let xs := S.candidates b
  choiceVisits 3 xs + (upTo 3 xs).length

omit [DecidableEq E] in
theorem create_le (h : S.Distinct) (b : Bool) : S.beforeCreate b ≤ 27 * S.count b := by
  have := choice_visits 3 (S.candidates b)
  rw [beforeCreate,count,← choices_length (h b)]
  omega

def attempts (sub : Inputs L d) :=
  (S.beforeCreate false + S.beforeCreate true) + S.batch.beforeKeep +
    S.batch.catalog.choices.length + (S.batch.catalog.book sub).trials

def attemptBound := 27 + (4^16)^9 + (4^16)^9 + Batch.factor

theorem attempts_le (h : S.Distinct) (k : S.SmallBatches) (sub : Inputs L d) :
    S.attempts sub ≤ (S.count false + S.count true) * attemptBound := by
  have le := S.length h
  rw [attempts,attemptBound,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) (S.trials h k sub)
  · rw [Nat.mul_comm,Nat.mul_add]
    exact Nat.add_le_add (S.create_le h _) (S.create_le h _)
  · exact (S.batch.beforeKeep_le (S.nine k)).trans (Nat.mul_le_mul_right _ le)
  · exact (S.batch.length (S.nine k)).trans (Nat.mul_le_mul_right _ le)

end Schemes
end ConvexOrthogonal.SPQR.Mixed
