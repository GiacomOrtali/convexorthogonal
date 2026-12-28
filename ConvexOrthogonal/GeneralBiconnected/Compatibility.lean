import ConvexOrthogonal.Preliminaries.Counts

/-!
§5.1, Three Caps and Compatibility, label `le:compat-substitution`.

A context is represented by the two pieces on either side of the occurrence.
For a cyclic word we can start the traversal at any cut outside the occurrence,
including one of its boundaries. No factor-length bound is imposed.
-/

namespace ConvexOrthogonal

namespace Dominates

variable {t : PathType} {s q p : Summary} {u w : Word}

theorem refl (t : PathType) (s : Summary) : Dominates t s s := by
  refine ⟨rfl, ?_⟩
  by_cases h : s.first = none
  · exact .inl h
  · exact .inr ⟨h, id, id⟩

theorem trans (h : Dominates t s q) (g : Dominates t q p) : Dominates t s p := by
  refine ⟨h.1.trans g.1, ?_⟩
  rcases h.2 with he | ⟨hne, hf, hl⟩
  · exact .inl he
  rcases g.2 with he | ⟨hp, gf, gl⟩
  · exact (hne he).elim
  · exact .inr ⟨hp, fun a => gf (hf a), fun b => gl (hl b)⟩

theorem rotation (h : Dominates t (summary u) (summary w)) : rot u = rot w := h.1

theorem of_old_empty (h : Dominates t (summary u) (summary w)) (hw : w = []) : u = [] := by
  rcases h.2 with h | h
  · exact List.head?_eq_none_iff.mp h
  · exact (h.1 (List.head?_eq_none_iff.mpr hw)).elim

theorem first_critical (h : Dominates t (summary u) (summary w))
    (hf : u.head? = some t.critical) : w.head? = some t.critical := by
  rcases h.2 with he | h
  · change u.head? = none at he
    simp [he] at hf
  · exact h.2.1 hf

theorem last_critical (h : Dominates t (summary u) (summary w))
    (hl : u.getLast? = some t.critical) : w.getLast? = some t.critical := by
  rcases h.2 with he | h
  · have hu : u = [] := List.head?_eq_none_iff.mp he
    simp [hu] at hl
  · exact h.2.2 hl

theorem of_ends (hr : rot u = rot w) (he : w = [] → u = [])
    (hf : u.head? = some t.critical → w.head? = some t.critical)
    (hl : u.getLast? = some t.critical → w.getLast? = some t.critical) :
    Dominates t (summary u) (summary w) := by
  refine ⟨hr, ?_⟩
  by_cases hu : u = []
  · exact .inl (List.head?_eq_none_iff.mpr hu)
  · exact .inr ⟨fun hw => hu (he (List.head?_eq_none_iff.mp hw)), hf, hl⟩

end Dominates

namespace Compatibility

open Letter

variable {t : PathType} {u w : Word}

private theorem first_append (a b : Word) (ha : a ≠ []) : (a ++ b).head? = a.head? := by
  cases a <;> simp_all

private theorem last_append (a b : Word) (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? := by
  rw [List.getLast?_append]
  cases h : b.getLast? with
  | none => exact (hb (List.getLast?_eq_none_iff.mp h)).elim
  | some _ => rfl

private theorem eq_T_of_ne_F {x : Option Letter} (hne : x ≠ none) (hf : x ≠ some F) :
    x = some T := by
  cases x with
  | none => exact (hne rfl).elim
  | some l => cases l <;> simp_all

/-- A nonempty word with zero rotation and no forbidden pair cannot have both
ends non-critical. The linear identity handles the two types with opposite signs. -/
theorem zero_end (hw : NoPair t.critical w) (hne : w ≠ []) (hr : rot w = 0) :
    w.head? = some t.critical ∨ w.getLast? = some t.critical := by
  have he := linear_identity w hne
  by_cases hf : w.head? = some t.critical
  · exact .inl hf
  by_cases hl : w.getLast? = some t.critical
  · exact .inr hl
  cases t with
  | I =>
    have h₁ := eq_T_of_ne_F (mt List.head?_eq_none_iff.mp hne) hf
    have h₂ := eq_T_of_ne_F (mt List.getLast?_eq_none_iff.mp hne) hl
    change caps w = 0 at hw
    simp only [hw, h₁, h₂, ite_true] at he
    omega
  | O =>
    change w.head? ≠ some T at hf
    change w.getLast? ≠ some T at hl
    change pairs T T w = 0 at hw
    simp only [hw, ite_eq_right hf, ite_eq_right hl] at he
    omega

/-- Substitution before a fixed suffix. In the deletion case the newly exposed
first letter is controlled by the forbidden pair at the old join. -/
theorem append_right (b : Word) (h : Dominates t (summary u) (summary w))
    (hu : NoPair t.critical u) (hx : NoPair t.critical (w ++ b)) :
    NoPair t.critical (u ++ b) ∧ Dominates t (summary (u ++ b)) (summary (w ++ b)) := by
  obtain ⟨hw, hb, hj⟩ := (noPair_append _ _ _).mp hx
  refine ⟨(noPair_append _ _ _).mpr ⟨hu, hb, fun hl => hj (h.last_critical hl)⟩, ?_⟩
  apply Dominates.of_ends
  · simp only [rot_append, h.rotation]
  · simp only [List.append_eq_nil_iff]
    exact fun ⟨ew, eb⟩ => ⟨h.of_old_empty ew, eb⟩
  · by_cases ew : w = []
    · simp [ew, h.of_old_empty ew]
    rw [first_append _ _ ew]
    by_cases eu : u = []
    · subst u
      rw [List.nil_append]
      have hr : rot w = 0 := h.rotation.symm
      intro hf
      exact (zero_end hw ew hr).resolve_right (fun hl => hj hl hf)
    · rw [first_append _ _ eu]
      exact h.first_critical
  · by_cases eb : b = []
    · simpa only [eb, List.append_nil] using h.last_critical
    · rw [last_append _ _ eb, last_append _ _ eb]
      exact id

/-- Substitution after a fixed prefix, including deletion at the right end. -/
theorem append_left (a : Word) (h : Dominates t (summary u) (summary w))
    (hu : NoPair t.critical u) (hx : NoPair t.critical (a ++ w)) :
    NoPair t.critical (a ++ u) ∧ Dominates t (summary (a ++ u)) (summary (a ++ w)) := by
  obtain ⟨ha, hw, hj⟩ := (noPair_append _ _ _).mp hx
  refine ⟨(noPair_append _ _ _).mpr ⟨ha, hu, fun hl hf => hj hl (h.first_critical hf)⟩, ?_⟩
  apply Dominates.of_ends
  · simp only [rot_append, h.rotation]
  · simp only [List.append_eq_nil_iff]
    exact fun ⟨ea, ew⟩ => ⟨ea, h.of_old_empty ew⟩
  · by_cases ea : a = []
    · simpa only [ea, List.nil_append] using h.first_critical
    · rw [first_append _ _ ea, first_append _ _ ea]
      exact id
  · by_cases ew : w = []
    · simp [ew, h.of_old_empty ew]
    rw [last_append _ _ ew]
    by_cases eu : u = []
    · subst u
      rw [List.append_nil]
      have hr : rot w = 0 := h.rotation.symm
      intro hl
      exact (zero_end hw ew hr).resolve_left (hj hl)
    · rw [last_append _ _ eu]
      exact h.last_critical

/-- Compatibility in an arbitrary context. The input need only pass the
linear forbidden-pair test. It may have any number of caps. -/
theorem in_context (a b : Word) (h : Dominates t (summary u) (summary w))
    (hu : NoPair t.critical u) (hx : NoPair t.critical (a ++ w ++ b)) :
    NoPair t.critical (a ++ u ++ b) ∧
    Dominates t (summary (a ++ u ++ b)) (summary (a ++ w ++ b)) := by
  have ha := ((noPair_append _ _ _).mp hx).1
  obtain ⟨hp, hd⟩ := append_left a h hu ha
  exact append_right b hd hp hx

theorem close_context (h : Dominates t (summary u) (summary w))
    (hu : NoPair t.critical u) (hw : CyclicNoPair t.critical w) :
    CyclicNoPair t.critical u :=
  (cyclicNoPair_iff _ _).mpr ⟨hu, fun hl hf =>
    ((cyclicNoPair_iff _ _).mp hw).2 (h.last_critical hl) (h.first_critical hf)⟩

private theorem mark_mono {x y : Option Letter} (h : x = some T → y = some T) :
    (if x = some T then (1 : Int) else 0) ≤ (if y = some T then (1 : Int) else 0) := by
  by_cases hx : x = some T
  · simp [hx, h hx]
  · simp only [ite_eq_right hx]
    split <;> omega

/-- For outer words dominance can only remove linear caps. -/
theorem caps_mono {w v : Word} (hw : NoPair .T w) (hv : NoPair .T v)
    (hd : Dominates .O (summary w) (summary v)) : caps w ≤ caps v := by
  by_cases ew : w = []
  · simp [ew, caps, pairs]
  have ev := mt hd.of_old_empty ew
  have h₁ := linear_identity w ew
  have h₂ := linear_identity v ev
  unfold NoPair at hw hv
  have hf := mark_mono hd.first_critical
  have hl := mark_mono hd.last_critical
  have hr := hd.rotation
  omega

theorem cyclic_caps_eq {w v : Word} (hw : CyclicNoPair .T w)
    (hv : CyclicNoPair .T v) (hr : rot w = rot v) : cyclicCaps w = cyclicCaps v := by
  have h₁ := cyclic_identity w
  have h₂ := cyclic_identity v
  unfold CyclicNoPair at hw hv
  omega

/-- `le:compat-substitution`, linear case. The first conjunction has no cap
limit on the original context. The last implication recovers admissibility. -/
theorem compat_substitution_linear (a b : Word) (_hw : Admissible t w)
    (hu : Admissible t u) (h : Dominates t (summary u) (summary w))
    (hx : NoPair t.critical (a ++ w ++ b)) :
    NoPair t.critical (a ++ u ++ b) ∧
    rot (a ++ u ++ b) = rot (a ++ w ++ b) ∧
    (t = .O → caps (a ++ u ++ b) ≤ caps (a ++ w ++ b)) ∧
    (Admissible t (a ++ w ++ b) →
      Admissible t (a ++ u ++ b) ∧
      Dominates t (summary (a ++ u ++ b)) (summary (a ++ w ++ b))) := by
  obtain ⟨hn, hd⟩ := in_context a b h hu.1 hx
  have hc : t = .O → caps (a ++ u ++ b) ≤ caps (a ++ w ++ b) := by
    rintro rfl
    exact caps_mono hn hx hd
  exact ⟨hn, hd.rotation, hc, fun hv => ⟨⟨hn, fun ht => Nat.le_trans (hc ht) (hv.2 ht)⟩, hd⟩⟩

/-- `le:compat-substitution`, cyclic case. For outer words the number of caps
is actually unchanged. A one-letter result is tested against itself. -/
theorem compat_substitution_cyclic (a b : Word) (_hw : Admissible t w)
    (hu : Admissible t u) (h : Dominates t (summary u) (summary w))
    (hx : CyclicNoPair t.critical (a ++ w ++ b)) :
    CyclicNoPair t.critical (a ++ u ++ b) ∧
    rot (a ++ u ++ b) = rot (a ++ w ++ b) ∧
    (t = .O → cyclicCaps (a ++ u ++ b) = cyclicCaps (a ++ w ++ b)) := by
  obtain ⟨hn, hd⟩ := in_context a b h hu.1 ((cyclicNoPair_iff _ _).mp hx).1
  have hc := close_context hd hn hx
  refine ⟨hc, hd.rotation, ?_⟩
  rintro rfl
  exact cyclic_caps_eq hc hx hd.rotation

end Compatibility
end ConvexOrthogonal

