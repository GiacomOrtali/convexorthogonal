import ConvexOrthogonal.SeriesParallel.ArraySolver

/-!
§4.5 le:all-tables, co:closure. A cost semantics for the finite scans.

An offer is one candidate sent to a minimum, including a rejected one.
Only finite offers reach the comparison pass. A probe compares one state
key in a sequential lookup. A query starts one such lookup. The event
counters are proof instrumentation and are not part of the stored data.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table

inductive Event where
  | offer | compare | add | test | sector | dominate | keep
  | query | probe | row | fetch | store | allocate | enumerate | product | active
  deriving DecidableEq, Repr

structure Run (A : Type) where
  out : A
  count : Event → Nat

namespace Run
variable {A B C : Type} {x : Run A} {y : Run B} {a b k : Nat}

def pure (x : A) : Run A := ⟨x,fun _ => 0⟩
def pay (x : Run A) (e : Event) (n : Nat := 1) : Run A :=
  ⟨x.out,fun i => x.count i + if i = e then n else 0⟩
def map (f : A → B) (x : Run A) : Run B := ⟨f x.out,x.count⟩
def bind (x : Run A) (f : A → Run B) : Run B :=
  let y := f x.out
  ⟨y.out,fun i => x.count i + y.count i⟩
def both (f : A → B → C) (x : Run A) (y : Run B) : Run C :=
  ⟨f x.out y.out,fun i => x.count i + y.count i⟩
def each (xs : List A) (f : A → Run B) : Run (List B) :=
  let ys := xs.map f
  ⟨ys.map Run.out,fun i => (ys.map fun y => y.count i).sum⟩

def Limited (x : Run A) (k : Nat) := ∀ i, x.count i ≤ k

theorem Limited.weaken (h : x.Limited a) (le : a ≤ b) : x.Limited b :=
  fun i => Nat.le_trans (h i) le

theorem free (x : A) : (pure x).Limited 0 := fun _ => Nat.le_refl _

theorem Limited.pay (h : x.Limited a) (e : Event) (k : Nat := 1) :
    (x.pay e k).Limited (a+k) := fun i =>
  Nat.add_le_add (h i) (by split <;> omega)

theorem Limited.map (h : x.Limited a) (f : A → B) : (x.map f).Limited a := h

theorem Limited.bind {f : A → Run B} (h : x.Limited a) (g : (f x.out).Limited b) :
    (x.bind f).Limited (a+b) := fun i => Nat.add_le_add (h i) (g i)

theorem Limited.both (f : A → B → C) (h : x.Limited a) (g : y.Limited b) :
    (Run.both f x y).Limited (a+b) := fun i => Nat.add_le_add (h i) (g i)

@[simp] theorem each_out (xs : List A) (f : A → Run B) :
    (each xs f).out = xs.map (fun x => (f x).out) := by
  simp [each,Function.comp_def]

theorem limited_each {xs : List A} {f : A → Run B}
    (h : ∀ x ∈ xs, (f x).Limited k) : (each xs f).Limited (xs.length*k) := by
  intro i
  induction xs with
  | nil => simp [each]
  | cons x xs ih =>
    change (f x).count i + (each xs f).count i ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h x List.mem_cons_self i) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

def winner (xs : List A) (f : A → Run Cost) : Run Cost :=
  let ys := each xs f
  let ns := ys.out.filterMap id
  ((ys.map (fun _ => ns.min?)).pay .offer xs.length).pay .compare (ns.length-1)

private theorem filter_map (xs : List A) (f : A → Cost) :
    (xs.map f).filterMap id = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs _ => simp

theorem winner_out (xs : List A) (f : A → Run Cost) :
    (winner xs f).out = best xs (fun x => (f x).out) := by
  change ((each xs f).out.filterMap id).min? = _
  rw [each_out,filter_map]
  rfl

theorem limited_winner {xs : List A} {f : A → Run Cost}
    (h : ∀ x ∈ xs, (f x).Limited k) (sz : xs.length ≤ a) :
    (winner xs f).Limited (a*(k+2)) := by
  have n : ((each xs f).out.filterMap id).length ≤ xs.length := by
    rw [each_out,filter_map]
    exact List.length_filterMap_le _ _
  apply Limited.weaken (((limited_each h).map _).pay .offer _ |>.pay .compare _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ sz)
  rw [Nat.mul_add,Nat.mul_two]
  omega

def any (f : A → Run Bool) : List A → Run Bool
  | [] => pure false
  | x :: xs => (f x).bind fun b => if b then pure true else any f xs

theorem any_out (xs : List A) (f : A → Run Bool) :
    (any f xs).out = xs.any (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [any,List.any_cons]
    simp only [bind]
    cases (f x).out <;> simp [pure,ih]

theorem limited_any {xs : List A} {f : A → Run Bool}
    (h : ∀ x, (f x).Limited k) : (any f xs).Limited (xs.length*k) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact free _
  | cons x xs ih =>
    rw [any,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Limited.bind (h x)
    split
    · exact (free _).weaken (Nat.zero_le _)
    · exact ih

end Run
end ConvexOrthogonal.SPQR.Meter
