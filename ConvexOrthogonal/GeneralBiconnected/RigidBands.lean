import ConvexOrthogonal.GeneralBiconnected.RigidPortNames

/-! §5.3. Give each non-leading dart in a frozen block a hidden
slot. The list of slot names at a bank is independent of the order
of any actual child rotation. -/
namespace ConvexOrthogonal.Oracle.Bundle
open Position
variable {J K E : Type} {B : Bundle J (Position J) K E}

structure Symbolic (B : Bundle J (Position J) K E) : Prop where
  enter : B.before = Position.join
  localNames : ∀ j, (B.model j).LocalNames j

variable (B : Bundle J (Position J) K E) (n : J × Bank → Nat)

def mark (x : J × Bank) := (List.range (n x)).map (Position.tail x)
def band (x : J × Bank) := B.visible x ++ mark n x
def run (xs : List (J × Bank)) := xs.flatMap (B.band n)

private theorem transpose {D : Type} (a b c d : List D) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

theorem split_run (xs : List (J × Bank)) :
    (B.run n xs).Perm (xs.flatMap B.visible ++ xs.flatMap (mark n)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [run,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,band]
    exact (ih.append_left _).trans (transpose _ _ _ _)

theorem mark_count (f : J × Bank → List (Dart E)) (len : ∀ x, n x = (f x).length)
    (xs : List (J × Bank)) :
    (xs.flatMap (mark n)).length = (xs.flatMap f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,mark,
      List.length_map,List.length_range,len]

variable {B} (h : B.Symbolic)

theorem run_size (B : Bundle J (Position J) K E) (xs : List (J × Bank)) : xs.length ≤ (B.run n xs).length := by
  rw [(B.split_run n xs).length_eq,List.length_append]
  apply Nat.le_add_right_of_le
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,visible,List.length_cons]
    omega

include h

theorem Symbolic.omitted {u v : PoleSpec (Dart E)} (q : State u v) (xs : List (J × Bank)) :
    (B.run n xs).filter (fun d => ((source q d).corner).isNone) = xs.flatMap (mark n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((B.band n x) ++ B.run n xs).filter _ = _
    have onMark : (mark n x).filter (fun d => ((source q d).corner).isNone) = mark n x := by
      apply List.filter_eq_self.mpr
      intro p hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      rfl
    have free : ((B.model x.1).exposedCorners x.2).filter
        (fun d => ((source q d).corner).isNone) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      obtain ⟨_,rfl⟩ := (h.localNames _).exposed _ hp
      exact Bool.false_ne_true
    rw [List.filter_append,ih,band,List.filter_append,onMark,visible,h.enter,
      List.filter_cons,free,List.flatMap_cons]
    rfl

theorem Symbolic.entrance (xs : List (J × Bank)) (x : J × Bank) :
    B.before x ∈ B.run n xs ↔ x ∈ xs := by
  rw [h.enter]
  constructor
  · intro hm
    obtain ⟨y,hy,hit⟩ := List.mem_flatMap.mp hm
    rcases List.mem_append.mp hit with vis | hidden
    · rcases List.mem_cons.mp vis with eq | m
      · rw [h.enter] at eq
        exact (Position.join.inj eq).symm ▸ hy
      obtain ⟨_,eq⟩ := (h.localNames _).exposed _ m
      cases eq
    obtain ⟨_,_,e⟩ := List.mem_map.mp hidden
    cases e
  intro m
  exact List.mem_flatMap.mpr ⟨x,m,List.mem_append_left _ (List.mem_cons.mpr (.inl
    (congrFun h.enter x).symm))⟩

end ConvexOrthogonal.Oracle.Bundle
