import ConvexOrthogonal.Preliminaries.Counts

/-! §4.2 (le:23). Compression of noTT words by deleting the FT of each FTF.
The bound is parametric, so it also applies to the three-cap gadgets. -/
namespace ConvexOrthogonal
open Letter

private theorem from_F (w : Word) (h : NoPair T (F :: w)) :
    ∃ z : Word, NoPair T (F :: z) ∧ summary (F :: z) = summary (F :: w) ∧
      caps (F :: z) = caps (F :: w) ∧ z.length ≤ w.length ∧ z.length ≤ caps (F :: w) + 1 := by
  match w with
  | [] => exact ⟨[], h, rfl, rfl, by decide, by decide⟩
  | [T] => exact ⟨[T], h, rfl, rfl, by decide, by decide⟩
  | T :: T :: _ => simp [noPair_cons] at h
  | F :: u =>
    obtain ⟨v, hn, hs, hc, hl, hb⟩ := from_F u ((noPair_cons _ _ _).mp h).1
    refine ⟨F :: v, (noPair_cons _ _ _).mpr ⟨hn, by simp⟩, ?_, ?_, by simpa, ?_⟩
    · simp only [summary, Summary.mk.injEq] at hs ⊢
      rw [rot_cons, rot_cons F (F :: u), hs.1, List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_cons_of_ne_nil (by simp : F :: u ≠ []), hs.2.2]
      simp
    · change 1 + caps (F :: v) = 1 + caps (F :: u)
      rw [hc]
    · change v.length + 1 ≤ 1 + caps (F :: u) + 1
      omega
  | T :: F :: u =>
    obtain ⟨v, hn, hs, hc, hl, hb⟩ :=
      from_F u ((noPair_cons _ _ _).mp ((noPair_cons _ _ _).mp h).1).1
    have hc' : caps (F :: T :: F :: u) = caps (F :: u) := by
      simp [caps, pairs, joinCount]
    refine ⟨v, hn, hs.trans ?_, hc.trans hc'.symm, by simp; omega, by rw [hc']; exact hb⟩
    simp [summary, Letter.val]
    <;> omega

theorem shorten_outer (w : Word) (h : NoPair .T w) :
    ∃ v : Word, NoPair .T v ∧ summary v = summary w ∧ caps v = caps w ∧
      v.length ≤ w.length ∧ v.length ≤ caps w + 3 := by
  match w with
  | [] => exact ⟨[], h, rfl, rfl, by decide, by decide⟩
  | [T] => exact ⟨[T], h, rfl, rfl, by decide, by decide⟩
  | T :: T :: _ => simp [noPair_cons] at h
  | F :: u =>
    obtain ⟨v, hn, hs, hc, hl, hb⟩ := from_F u h
    exact ⟨F :: v, hn, hs, hc, by simpa, by simp; omega⟩
  | T :: F :: u =>
    obtain ⟨v, hn, hs, hc, hl, hb⟩ := from_F u ((noPair_cons _ _ _).mp h).1
    refine ⟨T :: F :: v, (noPair_cons _ _ _).mpr ⟨hn, by simp⟩, ?_, ?_, by simpa, ?_⟩
    · simp only [summary, Summary.mk.injEq] at hs ⊢
      rw [rot_cons, rot_cons T (F :: u), hs.1, List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_cons_of_ne_nil (by simp : F :: u ≠ []), hs.2.2]
      simp
    · simpa [caps, pairs, joinCount] using hc
    · have : caps (T :: F :: u) = caps (F :: u) := by simp [caps, pairs, joinCount]
      rw [this]
      simp
      omega

end ConvexOrthogonal
