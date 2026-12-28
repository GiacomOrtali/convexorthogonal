import ConvexOrthogonal.Preliminaries.Words

/-! §2, Lemma 2.3 (le:4). The endpoint correction is counted even for a singleton. -/
namespace ConvexOrthogonal
open Letter

theorem rot_count (w : Word) : rot w = (w.count T : Int) - w.count F := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [Letter.val, ih] <;> omega

theorem linear_identity (w : Word) (h : w ≠ []) :
    rot w = (pairs T T w : Int) - caps w + (if w.head? = some T then (1 : Int) else 0) +
      (if w.getLast? = some T then (1 : Int) else 0) - 1 := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil => cases x <;> decide
    | cons y ys =>
      specialize ih (by simp)
      unfold caps at *
      rw [pairs.eq_2 T T x, pairs.eq_2 F F x, rot_cons x]
      cases x <;> cases y <;> simp [joinCount, Letter.val] at * <;> omega

/-- le:4(a) -/
theorem cyclic_identity (w : Word) : (cyclicPairs T T w : Int) - cyclicCaps w = rot w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have h := linear_identity (x :: xs) (by simp)
    obtain ⟨y,hy⟩ : ∃ y, (x :: xs).getLast? = some y := by
      exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    unfold caps at h
    cases x <;> cases y <;> simp [cyclicCaps, cyclicPairs, joinCount, hy] at * <;> omega

theorem outer_caps (w : Word) (h : CyclicNoPair T w) : (cyclicCaps w : Int) = -rot w := by
  have := cyclic_identity w
  unfold CyclicNoPair at h
  omega

theorem four_caps (w : Word) (h : CyclicNoPair T w) (r : rot w = -4) : cyclicCaps w = 4 := by
  have := outer_caps w h
  omega

/-- le:4(c) -/
theorem caps_eq (w : Word) (h : w ≠ []) (p : NoPair T w) :
    (caps w : Int) = (if w.head? = some T then (1 : Int) else 0) +
      (if w.getLast? = some T then (1 : Int) else 0) - 1 - rot w := by
  have := linear_identity w h
  unfold NoPair at p
  omega

/-- le:4(d) -/
theorem outer_bounds (w : Word) (p : NoPair T w) (b : caps w ≤ 4) :
    -5 ≤ rot w ∧ rot w ≤ 1 := by
  by_cases h : w = []
  · subst w; decide
  have := caps_eq w h p
  split at this <;> split at this <;> omega

theorem inner_bound (w : Word) (p : NoPair F w) : -1 ≤ rot w := by
  by_cases h : w = []
  · subst w; decide
  have := linear_identity w h
  change caps w = 0 at p
  split at this <;> split at this <;> omega

/-- F(TF)^j written recursively by removing the first FT. -/
def alternatingF : Nat → Word
  | 0 => [F]
  | j+1 => F :: T :: alternatingF j

theorem alternatingF_formula (j : Nat) :
    alternatingF j = F :: (List.replicate j [T, F]).flatten := by
  induction j with
  | zero => rfl
  | succ j ih => simp [alternatingF, ih, List.replicate_succ]

private theorem inner_eq_aux (w : Word) (p : NoPair F w) (r : rot w = -1) :
    ∃ j, w = alternatingF j := by
  match w with
  | [] => contradiction
  | T :: v =>
    have := inner_bound v ((noPair_cons _ _ _).mp p).1
    simp [Letter.val] at r
    omega
  | [F] => exact ⟨0,rfl⟩
  | F :: F :: _ => exact False.elim (((noPair_cons _ _ _).mp p).2 rfl rfl)
  | F :: T :: v =>
    have hv := ((noPair_cons _ _ _).mp ((noPair_cons _ _ _).mp p).1).1
    obtain ⟨j,hj⟩ := inner_eq_aux v hv (by simp [Letter.val] at r; omega)
    exact ⟨j+1, by rw [hj]; rfl⟩

/-- le:4(b), including uniqueness of the form of all minimizers. -/
theorem inner_eq (w : Word) (p : NoPair F w) :
    rot w = -1 ↔ ∃ j, w = F :: (List.replicate j [T,F]).flatten := by
  simp only [← alternatingF_formula]
  refine ⟨inner_eq_aux w p, ?_⟩
  rintro ⟨j,rfl⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have := ih ((noPair_cons _ _ _).mp ((noPair_cons _ _ _).mp p).1).1
    simp [alternatingF, Letter.val, this]

end ConvexOrthogonal
