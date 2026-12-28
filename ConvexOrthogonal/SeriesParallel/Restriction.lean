import ConvexOrthogonal.SeriesParallel.Ports
import ConvexOrthogonal.GeneralBiconnected.Root

/-!
§4.1 `le:22` . Transfer consecutive dart
segments to consecutive word factors, taking account of the omitted
sector at the starting pole. The topological assertion that the required
dart segments occur in a containing face or path is separate.
-/
namespace ConvexOrthogonal
variable {E : Type} {s z : Shape E} {u v : Side E}

@[simp] theorem Shape.boundary_append (s : Shape E) (x y : List (Dart E)) :
    s.boundary (x ++ y) = s.boundary x ++ s.boundary y := by
  simp [Shape.boundary]

theorem Side.pathWord (u : Side E) (s : Shape E) : s.pathWord u.darts = u.word s := rfl

/-- At the two poles no sector equality is required. The starting sector is
skipped and the last dart ends at the other pole, before its sector. -/
def Side.Inherited (p : Side E) (child parent : Shape E) : Prop :=
  (∀ d ∈ p.darts, child.turns d = parent.turns d) ∧
  (∀ d ∈ p.rest, child.sector d = parent.sector d)

theorem Side.Inherited.word_eq (h : u.Inherited z s) : u.word z = u.word s := by
  have he : z.boundary u.rest = s.boundary u.rest := by
    unfold Shape.boundary
    apply congrArg List.flatten
    apply List.map_congr_left
    intro d hd
    rw [Shape.chunk, Shape.chunk, h.2 d hd, h.1 d (List.mem_cons_of_mem _ hd)]
  rw [Side.word, Side.word, he, h.1 _ (by simp [darts])]

theorem Side.in_boundary {ds : List (Dart E)} (h : List.IsInfix u.darts ds) :
    List.IsInfix (u.word s) (s.boundary ds) :=
  s.path_infix u.darts ds h

theorem Side.in_side (h : List.IsInfix u.darts v.darts) :
    List.IsInfix (u.word s) (v.word s) := by
  obtain ⟨x, y, he⟩ := h
  cases x with
  | nil =>
    simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he
    refine ⟨[], s.boundary y, ?_⟩
    simp [Side.word, ← he.1, ← he.2]
  | cons d x =>
    simp only [List.cons_append, Side.darts, List.cons.injEq] at he
    have hu := Side.in_boundary (s := s) (u := u) (ds := v.rest) ⟨x, y, he.2⟩
    obtain ⟨a, b, hab⟩ := hu
    refine ⟨s.turns v.start ++ a, b, ?_⟩
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc a, hab, Side.word]

theorem Side.inherit_linear {t : PathType} (h : List.IsInfix u.darts v.darts)
    (hz : u.Inherited z s) (hv : Admissible t (v.word s)) :
    List.IsInfix (u.word z) (v.word s) ∧ Admissible t (u.word z) ∧
    caps (u.word z) ≤ caps (v.word s) := by
  rw [hz.word_eq]
  have hi := Side.in_side (s := s) h
  exact ⟨hi, hv.infix_of hi, caps_infix_le hi⟩

/-- A consecutive segment of a face, allowed to straddle the chosen cut. -/
def CyclicFactor {α : Type} (x w : List α) : Prop :=
  ∃ a b, w = a ++ b ∧ List.IsInfix x (b ++ a)

theorem Side.inherit_cyclic {t : PathType} {ds : List (Dart E)}
    (h : CyclicFactor u.darts ds) (hz : u.Inherited z s)
    (hv : CyclicNoPair t.critical (s.boundary ds))
    (hr : rot (s.boundary ds) = t.signed 4) :
    CyclicFactor (u.word z) (s.boundary ds) ∧ Admissible t (u.word z) ∧
    caps (u.word z) ≤ cyclicCaps (s.boundary ds) := by
  obtain ⟨a,b,rfl,hi⟩ := h
  rw [Shape.boundary_append] at hv hr ⊢
  rw [hz.word_eq]
  have hf := Side.in_boundary (s := s) hi
  rw [Shape.boundary_append] at hf
  have hn := ((cyclicNoPair_iff _ _).mp ((cyclicNoPair_rotate _ _ _).mp hv)).1
  have hc : caps (u.word s) ≤ cyclicCaps (s.boundary a ++ s.boundary b) := by
    apply Nat.le_trans (caps_infix_le hf)
    unfold cyclicCaps
    rw [cyclicPairs_rotate]
    exact Nat.le_add_right _ _
  refine ⟨⟨_, _, rfl, hf⟩, ⟨noPair_infix hf hn, ?_⟩, hc⟩
  rintro rfl
  exact Nat.le_trans hc (Nat.le_of_eq (four_caps _ hv hr))


end ConvexOrthogonal
