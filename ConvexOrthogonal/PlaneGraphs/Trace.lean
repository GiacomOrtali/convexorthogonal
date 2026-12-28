import ConvexOrthogonal.Preliminaries.Words

/-!
# Flows along a sequence of corners (§§3.1, 3.2 and 5.3)

The order here is always boundary order. The sign of a rotation changes
when the memory and radial arcs are reversed. Zero rotations occupy a
corner even though they have no letter in the word.
-/

namespace ConvexOrthogonal

abbrev Entries := List (Option Letter)

def Bit (a : Int) : Prop := 0 ≤ a ∧ a ≤ 1

instance (a : Int) : Decidable (Bit a) := by unfold Bit; infer_instance

def PathType.signed (t : PathType) (r : Int) : Int :=
  if t = .I then r else -r

def entryRot (e : Option Letter) : Int := (e.map Letter.val).getD 0

@[simp] theorem signed_some (t : PathType) (x : Letter) :
    t.signed (entryRot (some x)) = if x = t.critical then -1 else 1 := by
  cases t <;> cases x <;> decide

@[simp] theorem signed_none (t : PathType) : t.signed (entryRot none) = 0 := by
  cases t <;> decide

/-- Local conservation in boundary order. The indices are the corner sequence,
incoming and outgoing memory bits and total radial flow. Each constructor
chooses the next bit `m` and the individual radial flow `d`. For type O the
equation is `-ρ + a = m + d`, or equivalently `ρ + m + d = a`. -/
inductive Trace (t : PathType) (cap : Int) : Entries → Int → Int → Int → Prop
  | nil {a : Int} : Bit a → Trace t cap [] a a 0
  | cons {x : Option Letter} {xs : Entries} {a m b d z : Int} :
      Bit a → 0 ≤ d → d ≤ cap → t.signed (entryRot x) + a = m + d →
      Trace t cap xs m b z → Trace t cap (x :: xs) a b (d + z)

namespace Trace

variable {t : PathType} {cap a b z : Int} {xs : Entries}

theorem bounds (h : Trace t cap xs a b z) : Bit a ∧ Bit b ∧ 0 ≤ z := by
  induction h with
  | nil ha => exact ⟨ha, ha, by decide⟩
  | cons ha hd _ _ _ ih => exact ⟨ha, ih.2.1, by omega⟩

/-- Summing the corner equations cancels precisely the internal memory bits. -/
theorem total (h : Trace t cap xs a b z) :
    z = t.signed (rot (strip xs)) + a - b := by
  induction h with
  | nil => simp [strip, PathType.signed]
  | @cons x xs a m b d z _ _ _ eq _ ih =>
    cases x <;> cases t <;>
      simp [strip, PathType.signed, entryRot] at eq ih ⊢ <;> omega

theorem raise (h : Trace t cap xs a b z) {cap' : Int} (hle : cap ≤ cap') :
    Trace t cap' xs a b z := by
  induction h with
  | nil ha => exact .nil ha
  | cons ha hd hu he _ ih => exact .cons ha hd (Int.le_trans hu hle) he ih

/-- The backward implication needs only nonnegativity of the radial flows.
A critical letter consumes a bit, and flat corners cannot recreate one. -/
theorem necessary (h : Trace t cap xs a b z) :
    NoPair t.critical (strip xs) ∧
    ((strip xs).head? = some t.critical → a = 1) ∧
    ((strip xs).getLast? = some t.critical → b = 0) ∧
    (strip xs = [] → b ≤ a) := by
  induction h with
  | nil ha => simp [strip, NoPair, pairs]
  | @cons x xs a m b d z ha hd _ eq tail ih =>
    obtain ⟨hm, hb, _⟩ := tail.bounds
    unfold Bit at ha hm hb
    obtain ⟨no, first, last, empty⟩ := ih
    cases x with
    | none =>
      rw [signed_none] at eq
      change NoPair _ (strip xs) ∧ ((strip xs).head? = _ → _) ∧
        ((strip xs).getLast? = _ → _) ∧ (strip xs = [] → _)
      exact ⟨no, fun hf => by have := first hf; omega, last, fun he => by
        have := empty he
        omega⟩
    | some x =>
      have critical (hx : x = t.critical) : a = 1 ∧ m = 0 := by
        simp only [signed_some, hx, ↓reduceIte] at eq
        omega
      change NoPair _ (x :: strip xs) ∧ ((x :: strip xs).head? = _ → _) ∧
        ((x :: strip xs).getLast? = _ → _) ∧ (x :: strip xs = [] → _)
      refine ⟨(noPair_cons _ _ _).mpr ⟨no, ?_⟩, ?_, ?_, by simp⟩
      · intro hx hf
        have := first hf
        have := critical hx
        omega
      · intro hf
        exact (critical (Option.some.inj hf)).1
      · intro hl
        by_cases he : strip xs = []
        · rw [he] at hl
          have := critical (Option.some.inj hl)
          have := empty he
          omega
        · rw [List.getLast?_cons_of_ne_nil he] at hl
          exact last hl

end Trace
end ConvexOrthogonal
