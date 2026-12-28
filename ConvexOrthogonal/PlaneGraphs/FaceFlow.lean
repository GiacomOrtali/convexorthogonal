import ConvexOrthogonal.PlaneGraphs.Trace

/-!
# One-bit characterization of convex face words

§3.1, Lemma 3.1 (`le:9`), its outer-face counterpart, and the face
constraints from §3.3 (`le:12`). The closure equates the last memory
bit with the initial bit even when the sequence contains flat corners.
-/

namespace ConvexOrthogonal

namespace Trace

/-- On leaving a turn, the canonical memory bit records whether it was
noncritical. If every corner was flat the initial bit is unchanged. -/
def finalBit (t : PathType) (w : Word) (a : Int) : Int :=
  match w.getLast? with
  | none => a
  | some x => if x = t.critical then 0 else 1

private theorem finalBit_cons (t : PathType) (x : Letter) (w : Word) (a : Int) :
    finalBit t (x :: w) a = finalBit t w (if x = t.critical then 0 else 1) := by
  unfold finalBit
  rw [List.getLast?_cons]
  cases w.getLast? <;> rfl

/-- Construction in `le:9`. At a flat corner keep the bit. A critical
letter must consume a bit and any other letter fills it, with the old
value sent to the collector. Each radial flow thus has unit capacity. -/
theorem canonical {t : PathType} (xs : Entries) {a : Int} (ha : Bit a)
    (no : NoPair t.critical (strip xs))
    (first : (strip xs).head? = some t.critical → a = 1) :
    ∃ z, Trace t 1 xs a (finalBit t (strip xs) a) z := by
  induction xs generalizing a with
  | nil => exact ⟨0, .nil ha⟩
  | cons x xs ih =>
    cases x with
    | none =>
      obtain ⟨z, tail⟩ := ih ha no first
      exact ⟨0 + z, .cons ha (by decide) (by decide) (by simp) tail⟩
    | some x =>
      change NoPair _ (x :: strip xs) at no
      obtain ⟨rest, join⟩ := (noPair_cons _ _ _).mp no
      change ∃ z, Trace _ _ _ _ (finalBit t (x :: strip xs) a) z
      rw [finalBit_cons]
      by_cases hx : x = t.critical
      · simp only [hx, ↓reduceIte]
        obtain ⟨z, tail⟩ := ih (a := 0) (by decide) rest (fun h => (join hx h).elim)
        have h1 := first (congrArg some hx)
        exact ⟨0 + z, .cons ha (by decide) (by decide) (by simp [h1]) tail⟩
      · simp only [hx, ↓reduceIte]
        obtain ⟨z, tail⟩ := ih (a := 1) (by decide) rest (fun _ => rfl)
        exact ⟨a + z, .cons ha ha.1 ha.2 (by simp [hx]) tail⟩

end Trace

/-- The local constraints alone characterize the cyclic test, regardless
of total rotation. The proof also covers capacity two used in §5.4. -/
theorem cycle_trace_iff (t : PathType) (xs : Entries) {cap : Int} (hc : 1 ≤ cap) :
    CyclicNoPair t.critical (strip xs) ↔ ∃ a z, Trace t cap xs a a z := by
  rw [cyclicNoPair_iff]
  constructor
  · rintro ⟨no, close⟩
    let a : Int := if (strip xs).getLast? = some t.critical then 0 else 1
    have ha : Bit a := by unfold a; split <;> decide
    have first (hf : (strip xs).head? = some t.critical) : a = 1 := by
      have hlast : (strip xs).getLast? ≠ some t.critical := fun hl => close hl hf
      simp [a, hlast]
    have finish : Trace.finalBit t (strip xs) a = a := by
      unfold Trace.finalBit a
      cases (strip xs).getLast? <;> simp
    obtain ⟨z, flow⟩ := Trace.canonical xs ha no first
    rw [finish] at flow
    exact ⟨a, z, flow.raise hc⟩
  · rintro ⟨a, z, flow⟩
    obtain ⟨no, first, last, _⟩ := flow.necessary
    refine ⟨no, fun hl hf => ?_⟩
    have := first hf
    have := last hl
    omega

/-- §3.1, `le:9` (Lemma 3.1). Entries are exactly -1, 0, 1 via
`entryRot`. The two independent bit constraints are those in `Trace`.
The collector receives four, even without imposing that constraint. -/
theorem le_9 (xs : Entries) (h : rot (strip xs) = 4) :
    CyclicNoPair .F (strip xs) ↔ ∃ a, Trace .I 1 xs a a 4 := by
  rw [show Letter.F = PathType.I.critical from rfl, cycle_trace_iff .I xs (cap := 1) (by decide)]
  constructor
  · rintro ⟨a, z, flow⟩
    have hz := flow.total
    simp [h, PathType.signed] at hz
    exact ⟨a, hz ▸ flow⟩
  · rintro ⟨a, flow⟩
    exact ⟨a, 4, flow⟩

/-- §3.3, `le:12`, internal and outer faces. After reversing the memory
and radial arcs, the very same local equations enforce cyclic noTT and
rotation -4. The capacity-two version applies in §5.4. -/
theorem cycle_collector_iff (t : PathType) (xs : Entries) {cap : Int} (hc : 1 ≤ cap) :
    (∃ a, Trace t cap xs a a 4) ↔
      rot (strip xs) = t.signed 4 ∧ CyclicNoPair t.critical (strip xs) := by
  rw [cycle_trace_iff t xs hc]
  constructor
  · rintro ⟨a, flow⟩
    refine ⟨?_, a, 4, flow⟩
    have hz := flow.total
    cases t <;> simp [PathType.signed] at hz ⊢ <;> omega
  · rintro ⟨hrot, a, z, flow⟩
    have hz : z = 4 := by
      rw [flow.total, hrot]
      cases t <;> simp [PathType.signed]
    exact ⟨a, hz ▸ flow⟩

/-- Remark after Lemma 3.1, with the collector total made explicit. -/
theorem le_9_outer (xs : Entries) (h : rot (strip xs) = -4) :
    CyclicNoPair .T (strip xs) ↔ ∃ a, Trace .O 1 xs a a 4 := by
  rw [cycle_collector_iff .O xs (by decide)]
  exact (and_iff_right h).symm

end ConvexOrthogonal
