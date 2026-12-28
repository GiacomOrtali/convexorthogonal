import ConvexOrthogonal.PlaneGraphs.FaceFlow
import ConvexOrthogonal.Preliminaries.Embedding

/-!
# Individual arc variables (§3.2, `de:11`)

Equivalence between the recursive trace and explicit integral arc
assignments. The latter use the net angular flows directly, without
assuming that these flows encode sectors or that any word test passes.
-/

namespace ConvexOrthogonal

namespace FaceArcs

/-- In zero-based corner order, p i is the preceding memory bit,
p (i+1) the following bit and z i the radial flow. For type O the
equation is equivalent to ρ i + p (i+1) + z i = p i. -/
def Corners (t : PathType) (ρ : List Int) (p z : Nat → Int) : Prop :=
  Bit (p 0) ∧ ∀ i (hi : i < ρ.length),
    Bit (p (i+1)) ∧ Bit (z i) ∧ t.signed ρ[i] + p i = p (i+1) + z i

def radial (n : Nat) (z : Nat → Int) : Int :=
  (List.ofFn (fun i : Fin n => z i.val)).sum

/-- Internal and outer face balances including the collector. Only
indices 0 through k−1 for z and 0 through k for p are inspected. -/
def Cycle (t : PathType) (ρ : List Int) : Prop :=
  ∃ p z, Corners t ρ p z ∧ p 0 = p ρ.length ∧ radial ρ.length z = 4

private def prepend (a : Int) (f : Nat → Int) : Nat → Int
  | 0 => a
  | i+1 => f i

private theorem radial_cons (n : Nat) (z : Nat → Int) :
    radial (n+1) z = z 0 + radial n (fun i => z (i+1)) := by
  unfold radial
  rw [List.ofFn_succ, List.sum_cons]
  rfl

theorem of_trace {t : PathType} {xs : Entries} {a b d : Int} (h : Trace t 1 xs a b d) :
    ∃ p z, Corners t (xs.map entryRot) p z ∧ p 0 = a ∧
      p xs.length = b ∧ radial xs.length z = d := by
  induction h with
  | nil ha => exact ⟨fun _ => _, fun _ => 0, ⟨ha, by simp⟩, rfl, rfl, rfl⟩
  | @cons x xs a m b d s ha hd hc eq _ ih =>
    obtain ⟨p, z, ⟨hp, step⟩, h0, hb, hz⟩ := ih
    refine ⟨prepend a p, prepend d z, ⟨ha, ?_⟩, rfl, hb, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hp, ⟨hd, hc⟩, by rw [← h0] at eq; exact eq⟩
      | succ i => exact step i (Nat.lt_of_succ_lt_succ hi)
    · rw [List.length_cons, radial_cons, ← hz]
      rfl

theorem to_trace {t : PathType} {xs : Entries} {p z : Nat → Int}
    (h : Corners t (xs.map entryRot) p z) :
    Trace t 1 xs (p 0) (p xs.length) (radial xs.length z) := by
  induction xs generalizing p z with
  | nil => exact .nil h.1
  | cons x xs ih =>
    obtain ⟨hm, hd, eq⟩ := h.2 0 (by simp)
    rw [List.length_cons, radial_cons]
    have tail : Corners t (xs.map entryRot) (fun i => p (i+1)) (fun i => z (i+1)) :=
      ⟨hm, fun i hi => h.2 (i+1) (Nat.succ_lt_succ hi)⟩
    exact .cons h.1 hd.1 hd.2 eq (ih tail)

/-- Combining the indexed equations and the collector gives exactly
the desired rotation and cyclic test. -/
theorem cycle_iff (t : PathType) (xs : Entries) :
    Cycle t (xs.map entryRot) ↔
      rot (strip xs) = t.signed 4 ∧ CyclicNoPair t.critical (strip xs) := by
  rw [← cycle_collector_iff t xs (cap := 1) (by decide)]
  unfold Cycle
  rw [List.length_map]
  constructor
  · rintro ⟨p, z, h, close, total⟩
    have tr := to_trace h
    rw [← close, total] at tr
    exact ⟨p 0, tr⟩
  · rintro ⟨a, h⟩
    obtain ⟨p, z, step, h0, hk, total⟩ := of_trace h
    exact ⟨p, z, step, h0.trans hk.symm, total⟩

/-- §6 contracts all radial arcs of the outer face and drops the memory
loops. Conservation at the resulting node of supply four imposes the
single equation that net angular inflow is minus four. -/
def Balance (t : PathType) (ρ : List Int) (outerTest : Bool) : Prop :=
  if t.tested outerTest then Cycle t ρ else ρ.sum = -4

theorem sum_entries (xs : Entries) : (xs.map entryRot).sum = rot (strip xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [strip, entryRot] at ih ⊢ <;> simp [ih]

theorem balance_iff (t : PathType) (xs : Entries) (outerTest : Bool) :
    Balance t (xs.map entryRot) outerTest ↔ t.faceWord (strip xs) outerTest := by
  unfold Balance PathType.faceWord
  split
  · exact cycle_iff _ _
  next h =>
    have ht : t = .O := by cases t <;> cases outerTest <;> simp_all [PathType.tested]
    rw [ht, sum_entries, and_true]
    rfl

end FaceArcs
end ConvexOrthogonal
