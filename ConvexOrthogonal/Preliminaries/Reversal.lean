import ConvexOrthogonal.Preliminaries.Words

namespace ConvexOrthogonal
open Letter
@[simp] theorem flip_flip (x : Letter) : x.flip.flip = x := by cases x <;> rfl
@[simp] theorem rot_reverse (w : Word) : rot w.reverse = rot w := by
  induction w <;> simp_all [Int.add_comm]

@[simp] theorem bar_append (u v : Word) : bar (u ++ v) = bar v ++ bar u := by
  simp [bar]

@[simp] theorem bar_bar (w : Word) : bar (bar w) = w := by
  simp [bar, List.map_reverse, Function.comp_def]

@[simp] theorem rot_bar (w : Word) : rot (bar w) = -rot w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [show bar (x :: w) = bar w ++ [x.flip] by simp [bar]]
    cases x <;> simp [Letter.val, Letter.flip, ih] <;> omega
@[simp] theorem bar_length (w : Word) : (bar w).length = w.length := by simp [bar]

theorem summary_bar {u v : Word} (h : summary u = summary v) :
    summary (bar u) = summary (bar v) := by
  simp only [summary, Summary.mk.injEq] at h ⊢
  refine ⟨by rw [rot_bar, rot_bar, h.1], ?_, ?_⟩ <;> simp [bar, h.2.1, h.2.2]

theorem noPair_bar (c : Letter) (w : Word) : NoPair c (bar w) ↔ NoPair c.flip w := by
  induction w with
  | nil => simp [bar, NoPair, pairs]
  | cons x w ih =>
    rw [show bar (x :: w) = bar w ++ [x.flip] by simp [bar], noPair_append, ih,
      noPair_cons, noPair_cons]
    have hl : (bar w).getLast? = w.head?.map Letter.flip := by simp [bar]
    rw [hl]
    cases c <;> cases x <;> cases w.head? with
    | none => simp [NoPair, pairs, Letter.flip]
    | some y => cases y <;> simp [NoPair, pairs, Letter.flip]
end ConvexOrthogonal
