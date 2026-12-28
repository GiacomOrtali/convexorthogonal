import ConvexOrthogonal.PlaneGraphs.Trace
import ConvexOrthogonal.GeneralBiconnected.Compatibility

/-!
# §5.3.2–§5.3.3. Boundary Path Constraints

The input is a list of corner rotations, including the flat corners. The sign
of the angular contribution is reversed for type O. Both end adjustments are
kept even when there is just one corner. A trace uses integral flows and its
last index records the sum of all radial flows.
-/

namespace ConvexOrthogonal

/-- At capacity two the local constraints on a nonempty path are sufficient
for balancing all corners. This step does not impose the collector equation. -/
theorem Trace.path_complete {t : PathType} {xs : Entries} {a b : Int}
    (ha : Bit a) (hb : Bit b) (hx : xs ≠ [])
    (hn : NoPair t.critical (strip xs))
    (hf : (strip xs).head? = some t.critical → a = 1)
    (hl : (strip xs).getLast? = some t.critical → b = 0)
    (he : strip xs = [] → b ≤ a) :
    ∃ z, Trace t 2 xs a b z := by
  -- With no corner at all there is nowhere to discharge an extra unit.
  have hnil : xs = [] → a = b := fun h => (hx h).elim
  clear hx
  induction xs generalizing a with
  | nil =>
    rw [← hnil rfl]
    exact ⟨0, .nil ha⟩
  | cons x xs ih =>
    cases x with
    | none =>
      -- Pass the input bit on. At a last flat corner discharge any excess.
      by_cases h : xs = []
      · subst xs
        have hle := he rfl
        refine ⟨a - b + 0, .cons (m := b) ha (by omega) ?_ ?_ (.nil hb)⟩
        · unfold Bit at ha hb
          omega
        · rw [signed_none]
          omega
      · obtain ⟨z, tr⟩ := ih ha hn hf hl he (fun hn => (h hn).elim)
        exact ⟨0 + z, .cons ha (by decide) (by decide) (by rw [signed_none]; omega) tr⟩
    | some x =>
      change NoPair _ (x :: strip xs) at hn
      change (x :: strip xs).head? = _ → _ at hf
      change (x :: strip xs).getLast? = _ → _ at hl
      obtain ⟨rest, join⟩ := (noPair_cons _ _ _).mp hn
      have last : (strip xs).getLast? = some t.critical → b = 0 := by
        intro h
        have hne : strip xs ≠ [] := by intro e; simp [e] at h
        exact hl (by rw [List.getLast?_cons_of_ne_nil hne, h])
      by_cases hc : x = t.critical
      · -- A critical turn consumes precisely one unit and passes none.
        have ha1 := hf (by simp [hc])
        have hb0 : strip xs = [] → b = 0 := fun h => hl (by simp [h, hc])
        obtain ⟨z, tr⟩ := ih (a := 0) (by unfold Bit; omega) rest
          (fun h => (join hc h).elim) last (fun h => by rw [hb0 h]; omega)
          (fun h => (hb0 (by rw [h]; rfl)).symm)
        exact ⟨0 + z, .cons ha (by decide) (by decide)
          (by rw [signed_some, ite_eq_left hc]; omega) tr⟩
      · -- A noncritical turn can connect any two bits. If no turn
        -- follows it, pass the target bit through the trailing flats.
        let m := if strip xs = [] then b else 1
        have hm : Bit m := by
          unfold m
          split
          · exact hb
          · unfold Bit; omega
        have hm1 : (strip xs).head? = some t.critical → m = 1 := by
          intro h
          have hne : strip xs ≠ [] := by intro e; simp [e] at h
          exact ite_eq_right hne
        have hmb : strip xs = [] → m = b := fun h => ite_eq_left h
        obtain ⟨z, tr⟩ := ih hm rest hm1 last (fun h => by rw [hmb h]; omega)
          (fun h => hmb (by rw [h]; rfl))
        refine ⟨1 + a - m + z, .cons ha ?_ ?_ ?_ tr⟩
        · unfold Bit at ha hm
          omega
        · unfold Bit at ha hm
          omega
        · rw [signed_some, ite_eq_right hc]
          omega

namespace PathFlow

/-- Extra supply at the first corner for I, extra demand for O. -/
def initial (t : PathType) (q : Summary) : Int :=
  if q.first = some t.critical then 1 else 0

/-- Extra demand at the last corner for I, extra supply for O. -/
def terminal (t : PathType) (q : Summary) : Int :=
  if q.last = some t.critical then 0 else 1

/-- Path subnetwork for a nonempty request, including the collector balance. -/
def Feasible (t : PathType) (xs : Entries) (q : Summary) : Prop :=
  Trace t 2 xs (initial t q) (terminal t q)
    (t.signed q.r + initial t q - terminal t q)

theorem initial_bit (t : PathType) (q : Summary) : Bit (initial t q) := by
  unfold initial Bit
  split <;> omega

theorem terminal_bit (t : PathType) (q : Summary) : Bit (terminal t q) := by
  unfold terminal Bit
  split <;> omega

theorem initial_one (t : PathType) (q : Summary) :
    initial t q = 1 ↔ q.first = some t.critical := by
  simp [initial]

theorem terminal_zero (t : PathType) (q : Summary) :
    terminal t q = 0 ↔ q.last = some t.critical := by
  simp [terminal]

/-- §5.3.3, the empty-word obstruction. Balance the corners of a realization
of the request. Nonnegative total radial flow proves that, at rotation zero,
the final bit cannot exceed the initial one. This uses only the construction
above and telescoping, so it works for both types without using dominance. -/
theorem zero_rotation {t : PathType} {w : Word} (hw : w ≠ [])
    (hn : NoPair t.critical w) (hr : rot w = 0) :
    terminal t (summary w) ≤ initial t (summary w) := by
  have hs : strip (w.map some) = w := by simp [strip, List.filterMap_map]
  obtain ⟨z, tr⟩ := Trace.path_complete (t := t) (xs := w.map some)
    (initial_bit t (summary w)) (terminal_bit t (summary w))
    (by simpa using hw) (by rwa [hs])
    (by rw [hs]; exact (initial_one t (summary w)).mpr)
    (by rw [hs]; exact (terminal_zero t (summary w)).mpr)
    (by rw [hs]; exact fun h => (hw h).elim)
  have ht := tr.total
  have hz := tr.bounds.2.2
  simp [hs, hr, PathType.signed] at ht
  omega

/-- Comparing the sum of the corner equations with the collector equation. -/
theorem Feasible.rotation {t : PathType} {xs : Entries} {q : Summary}
    (h : Feasible t xs q) : rot (strip xs) = q.r := by
  have H := Trace.total h
  cases t <;> simp [PathType.signed] at H <;> omega

theorem Feasible.dominates {t : PathType} {xs : Entries} {q : Summary}
    (h : Feasible t xs q) (hq : q.first ≠ none) :
    Dominates t (summary (strip xs)) q := by
  obtain ⟨_, hf, hl, _⟩ := Trace.necessary h
  exact ⟨h.rotation, .inr ⟨hq, fun h => (initial_one t q).mp (hf h),
    fun h => (terminal_zero t q).mp (hl h)⟩⟩

/-- Sufficiency, including an all-flat path and the one-corner case. -/
theorem of_dominates {t : PathType} {xs : Entries} {w : Word}
    (hx : xs ≠ []) (hw : w ≠ []) (hn : NoPair t.critical w)
    (hp : NoPair t.critical (strip xs))
    (hd : Dominates t (summary (strip xs)) (summary w)) :
    Feasible t xs (summary w) := by
  have hr : rot (strip xs) = rot w := hd.1
  have hf : (strip xs).head? = some t.critical → initial t (summary w) = 1 := by
    rw [initial_one]
    exact hd.first_critical
  have hl : (strip xs).getLast? = some t.critical → terminal t (summary w) = 0 := by
    rw [terminal_zero]
    exact hd.last_critical
  have he : strip xs = [] → terminal t (summary w) ≤ initial t (summary w) := by
    intro e
    apply zero_rotation hw hn
    rw [← hr, e, rot_nil]
  obtain ⟨z, tr⟩ := Trace.path_complete (initial_bit _ _) (terminal_bit _ _) hx hp hf hl he
  have e := tr.total
  rw [hr] at e
  rw [e] at tr
  exact tr

/-- On type O paths the cap count cannot increase. In particular this
preserves the three-cap restriction of the R-oracle. -/
theorem Feasible.caps_le {xs : Entries} {w : Word} (h : Feasible .O xs (summary w))
    (hw : w ≠ []) (hn : NoPair .T w) :
    caps (strip xs) ≤ caps w :=
  Compatibility.caps_mono (Trace.necessary h).1 hn
    (h.dominates (mt List.head?_eq_none_iff.mp hw))

/-- §5.3.3, Lemma 5.7 (`le:terminal-requirements`). The state definition
requires the summary to be realizable. Only its three fields enter the
network. The theorem works even for a request with four caps. -/
theorem le_terminal_requirements {t : PathType} {xs : Entries} {q : Summary}
    (hx : xs ≠ []) (hq : q.first ≠ none)
    (real : ∃ w, Admissible t w ∧ summary w = q) :
    Feasible t xs q ↔ Admissible t (strip xs) ∧ Dominates t (summary (strip xs)) q := by
  obtain ⟨w, hw, rfl⟩ := real
  have hn : w ≠ [] := fun h => hq (List.head?_eq_none_iff.mpr h)
  constructor
  · intro h
    refine ⟨⟨(Trace.necessary h).1, ?_⟩, h.dominates hq⟩
    rintro rfl
    exact Nat.le_trans (h.caps_le hn hw.1) (hw.2 rfl)
  · rintro ⟨hp, hd⟩
    exact of_dominates hx hn hw.1 hp.1 hd

/-- §5.3.2, empty-summary mask at the level of corner assignments.
After the fixed-corner check and with angular capacities set to zero,
the admissible net angular contribution at each corner is exactly zero. -/
def Masked (t : PathType) (xs : Entries) : Prop :=
  (∀ x ∈ xs, entryRot x = 0) ∧ Trace t 2 xs 0 0 0

theorem all_flat_iff (xs : Entries) : (∀ x ∈ xs, entryRot x = 0) ↔ strip xs = [] := by
  induction xs with
  | nil => simp [strip]
  | cons x xs ih =>
    rw [List.forall_mem_cons, ih]
    cases x with
    | none => simp [entryRot, strip]
    | some l => cases l <;> simp [entryRot, strip, Letter.val]

theorem masked_iff (t : PathType) (xs : Entries) : Masked t xs ↔ strip xs = [] := by
  unfold Masked
  rw [all_flat_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  induction xs with
  | nil => exact .nil (by decide)
  | cons x xs ih =>
    cases x with
    | none =>
      exact .cons (d := 0) (z := 0) (by decide) (by decide) (by decide) (by simp) (ih h)
    | some _ => contradiction

end PathFlow
end ConvexOrthogonal
