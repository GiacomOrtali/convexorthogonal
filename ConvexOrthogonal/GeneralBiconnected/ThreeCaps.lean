import ConvexOrthogonal.Preliminaries.Counts

/-!
§5.1 `le:three-cap-root`, word part. A cut is an arbitrary choice of start
in a cyclic word. The geometric choice of a real edge and the SPQR restriction
of boundary paths are separate obligations.
-/

namespace ConvexOrthogonal
open Letter

/-- All cyclic pair counts are independent of the chosen cut. -/
theorem cyclicPairs_rotate (x y : Letter) (a b : Word) :
    cyclicPairs x y (a ++ b) = cyclicPairs x y (b ++ a) := by
  cases a with
  | nil => simp
  | cons s u =>
    cases b with
    | nil => simp
    | cons t v =>
      unfold cyclicPairs
      rw [pairs_append, pairs_append, List.getLast?_append, List.getLast?_append,
        List.head?_append, List.head?_append]
      simp only [List.getLast?_cons, List.head?_cons, Option.some_or]
      omega

theorem cyclicNoPair_rotate (x : Letter) (a b : Word) :
    CyclicNoPair x (a ++ b) ↔ CyclicNoPair x (b ++ a) := by
  unfold CyclicNoPair
  rw [cyclicPairs_rotate]

/-- Every occurrence counted in the smaller linear word remains an occurrence
in the larger one. Infix means consecutive factor, not arbitrary subsequence. -/
theorem pairs_infix_le {u w : Word} (h : List.IsInfix u w) (x y : Letter) :
    pairs x y u ≤ pairs x y w := by
  obtain ⟨a, b, rfl⟩ := h
  rw [pairs_append, pairs_append]
  omega

theorem caps_infix_le {u w : Word} (h : List.IsInfix u w) : caps u ≤ caps w :=
  pairs_infix_le h F F

theorem noPair_infix {u w : Word} {c : Letter} (h : List.IsInfix u w) (hw : NoPair c w) :
    NoPair c u := Nat.eq_zero_of_le_zero (Nat.le_trans (pairs_infix_le h c c) (Nat.le_of_eq hw))

namespace ThreeCaps

/-- An interior cap occurs as a contiguous factor `FF`. -/
theorem linear_cap {w : Word} (h : 0 < caps w) : List.IsInfix [F, F] w := by
  induction w with
  | nil => simp [caps, pairs] at h
  | cons x w ih =>
    by_cases hw : 0 < caps w
    · obtain ⟨a, b, rfl⟩ := ih hw
      exact ⟨x :: a, b, rfl⟩
    · unfold caps at h hw
      rw [pairs] at h
      unfold joinCount at h
      split at h
      · rename_i hj
        have hx := Option.some.inj hj.1
        obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp hj.2
        subst x
        exact ⟨[], v, rfl⟩
      · omega

/-- Cutting at a cyclic cap exposes two letters F. This includes the case
where the cap already joins the last to the first letter. -/
theorem exists_cap_cut (w : Word) (h : 0 < cyclicCaps w) :
    ∃ a b : Word, w = a ++ b ∧ (b ++ a).head? = some F ∧ (b ++ a).getLast? = some F := by
  by_cases hw : 0 < caps w
  · obtain ⟨u, v, rfl⟩ := linear_cap hw
    refine ⟨u ++ [F], F :: v, ?_, rfl, ?_⟩
    · simp
    · rw [← List.append_assoc, List.getLast?_append]
      rfl
  · unfold caps at hw
    unfold cyclicCaps cyclicPairs joinCount at h
    split at h
    · rename_i hj
      exact ⟨w, [], List.append_nil w |>.symm, hj.2, hj.1⟩
    · omega

/-- Word assertion used in `le:three-cap-root`. A cyclic noTT word of rotation
−4 has a cut leaving exactly three linear caps. At this cut every contiguous
factor passes noTT and has at most three caps. -/
theorem exists_three_cap_cut (w : Word) (hn : CyclicNoPair T w) (hr : rot w = -4) :
    ∃ a b : Word, w = a ++ b ∧ (b ++ a).head? = some F ∧ (b ++ a).getLast? = some F ∧
      caps (b ++ a) = 3 ∧ ∀ u : Word, List.IsInfix u (b ++ a) → NoPair T u ∧ caps u ≤ 3 := by
  have hc := four_caps w hn hr
  obtain ⟨a, b, rfl, hf, hl⟩ := exists_cap_cut w (by omega)
  have hc' : cyclicCaps (b ++ a) = 4 := (cyclicPairs_rotate F F b a).trans hc
  have hlin : caps (b ++ a) = 3 := by
    simp only [cyclicCaps, cyclicPairs, joinCount, hf, hl, and_self, ite_true] at hc'
    unfold caps
    omega
  have hfree := ((cyclicNoPair_iff _ _).mp ((cyclicNoPair_rotate _ _ _).mp hn)).1
  exact ⟨a, b, rfl, hf, hl, hlin, fun _ hu =>
    ⟨noPair_infix hu hfree, Nat.le_trans (caps_infix_le hu) (Nat.le_of_eq hlin)⟩⟩

/-- §5.3.1 `sec:oracle-children`. Disjoint factors with at least one cap each
can be counted without charging caps created at joins. Empty factors are allowed. -/
theorem capped_factors_le (ws : List Word) :
    ws.countP (fun w => decide (0 < caps w)) ≤ caps ws.flatten := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    rw [List.flatten_cons, List.countP_cons]
    unfold caps at *
    rw [pairs_append]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem at_most_three_factors (ws : List Word) (h : caps ws.flatten ≤ 3) :
    ws.countP (fun w => decide (0 < caps w)) ≤ 3 := Nat.le_trans (capped_factors_le ws) h

end ThreeCaps
end ConvexOrthogonal

