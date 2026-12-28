import Std

/-! §2, de:3. A list has a chosen cut. Cyclic tests also inspect the closing pair. -/
namespace ConvexOrthogonal
inductive Letter where
  | T | F
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def Letter.flip : Letter → Letter | T => F | F => T
def Letter.val : Letter → Int | T => 1 | F => -1
def rot : Word → Int
  | [] => 0
  | x :: xs => x.val + rot xs
@[simp] theorem rot_nil : rot [] = 0 := rfl
@[simp] theorem rot_cons (x : Letter) (w : Word) : rot (x :: w) = x.val + rot w := rfl
@[simp] theorem rot_append (u v : Word) : rot (u ++ v) = rot u + rot v := by
  induction u <;> simp_all [Int.add_assoc]

def strip (w : List (Option Letter)) : Word := w.filterMap id
def bar (w : Word) := w.reverse.map Letter.flip
structure Summary where
  r : Int
  first : Option Letter
  last : Option Letter
  deriving DecidableEq, Repr
def summary (w : Word) : Summary := ⟨rot w, w.head?, w.getLast?⟩

def joinCount (a b : Letter) (x y : Option Letter) : Nat :=
  if x = some a ∧ y = some b then 1 else 0
def pairs (a b : Letter) : Word → Nat
  | [] => 0
  | x :: w => joinCount a b (some x) w.head? + pairs a b w
def cyclicPairs (a b : Letter) (w : Word) :=
  pairs a b w + joinCount a b w.getLast? w.head?
def caps := pairs F F
def cyclicCaps := cyclicPairs F F
def NoPair (c : Letter) (w : Word) := pairs c c w = 0
def CyclicNoPair (c : Letter) (w : Word) := cyclicPairs c c w = 0

theorem noPair_cons (c x : Letter) (w : Word) :
    NoPair c (x::w) ↔ NoPair c w ∧ (x = c → w.head? ≠ some c) := by
  simp [NoPair, pairs, joinCount, and_comm, not_and, Ne]

theorem cyclicNoPair_iff (c : Letter) (w : Word) :
    CyclicNoPair c w ↔ NoPair c w ∧ (w.getLast? = some c → w.head? ≠ some c) := by
  simp [CyclicNoPair, cyclicPairs, NoPair, joinCount, not_and, Ne]

theorem pairs_append (a b : Letter) (u v : Word) :
    pairs a b (u ++ v) = pairs a b u + pairs a b v + joinCount a b u.getLast? v.head? := by
  induction u with
  | nil => simp [pairs, joinCount]
  | cons x w ih =>
    cases w with
    | nil => simp [pairs, joinCount, Nat.add_comm]
    | cons y ys =>
      rw [List.cons_append, pairs, ih, pairs.eq_2 a b x (y :: ys)]
      simp [Nat.add_assoc]

theorem noPair_append (c : Letter) (u v : Word) :
    NoPair c (u ++ v) ↔ NoPair c u ∧ NoPair c v ∧ (u.getLast? = some c → v.head? ≠ some c) := by
  simp [NoPair, pairs_append, joinCount, and_assoc, not_and, Ne]

/-! §4.1 de:19 and §5.1. Dominates is used on realizable summaries. -/
inductive PathType where
  | I | O
  deriving DecidableEq, Repr
def PathType.critical : PathType → Letter | .I => F | .O => T
def Admissible (t : PathType) (w : Word) :=
  NoPair t.critical w ∧ (t = .O → caps w ≤ 4)
def Dominates (t : PathType) (s q : Summary) :=
  s.r = q.r ∧ (s.first = none ∨ (q.first ≠ none ∧
    (s.first = some t.critical → q.first = some t.critical) ∧
    (s.last = some t.critical → q.last = some t.critical)))

end ConvexOrthogonal
