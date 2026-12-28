import ConvexOrthogonal.GeneralBiconnected.ContextFill

/-! §4 le:21(b). Transfer all linear paths and cyclic walks
after filling the distinguished slot. -/
namespace ConvexOrthogonal.Oracle.Seam.Replacement
open PartialShape
variable {J E : Type} {S : Seam J E} {k : J} {x : Item E}
    {u v : PoleSpec (Dart E)} {s : State u v}
    (h : Replacement S k x s) [DecidableEq J]

private theorem append {a b c d : Word} (l : SameInContext a b) (r : SameInContext c d) :
    SameInContext (a ++ c) (b ++ d) := by
  intro i j
  simpa only [List.append_assoc] using
    (show Counts.read (i ++ a ++ (c ++ j)) = Counts.read (i ++ b ++ d ++ j) from by
      rw [l i (c ++ j)]
      simpa only [List.append_assoc] using r (i ++ b) j)

theorem side_word (y : J × Bank) :
    SameInContext (side (S.item y.1) y.2) (side (h.put.item y.1) y.2) := by
  by_cases e : y.1 = k
  · rw [e,h.hit]
    have t := h.old.replace h.fresh
    cases y.2
    · exact t.2.1
    · exact t.2.2.1
  rw [h.keep e]
  exact fun _ _ => rfl

theorem cycle_word (xs : List (J × Bank)) :
    SameInContext (S.cycleWord xs) (h.put.cycleWord xs) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons y ys ih =>
    exact append (append (a:=(S.join y).toList) (b:=(S.join y).toList)
      (fun _ _ => rfl) (h.side_word y)) ih

variable [DecidableEq E]

theorem path_word (y : J × Bank) (xs : List (J × Bank)) (t : PathType) :
    summary ((S.path y xs).word S.shape) = summary ((h.put.path y xs).word h.put.shape) ∧
    (Admissible t ((S.path y xs).word S.shape) ↔
      Admissible t ((h.put.path y xs).word h.put.shape)) := by
  rw [S.open_path,h.put.open_path]
  have z := (append (h.side_word y) (h.cycle_word xs)).linear [] [] t
  simp only [List.nil_append,List.append_nil] at z
  exact ⟨z.1,z.2.1⟩

theorem face_word (xs : List (J × Bank)) (t : PathType) :
    Join.Closed t (S.shape.boundary (S.walk xs)) ↔
    Join.Closed t (h.put.shape.boundary (h.put.walk xs)) := by
  rw [S.cycle,h.put.cycle]
  have z := (h.cycle_word xs).cyclic [] [] t
  simp only [List.nil_append,List.append_nil] at z
  rw [Join.Closed,Join.Closed,z.1,z.2.1]

theorem internal (T : Skeleton S)
    (old : ∀ l ∈ T.graph.inner, Join.Closed .I (S.shape.boundary l)) :
    ∀ l ∈ (h.fill T).graph.inner, Join.Closed .I (h.put.shape.boundary l) := by
  intro l m
  rcases List.mem_append.mp m with a | b
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp a
    exact (h.face_word xs .I).mp (old _ (List.mem_append_left _ (List.mem_map_of_mem hx)))
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp b
  exact h.put.unchanged j hj

end ConvexOrthogonal.Oracle.Seam.Replacement
