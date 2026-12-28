import ConvexOrthogonal.GeneralBiconnected.RigidUnique

/-! §5.3. Locate a symbolic vertex by a remaining entrance.
After the cut each terminal star still has at least one such
entrance, since the original rigid star had degree at least three. -/
namespace ConvexOrthogonal.Oracle.Bundle
open Position Wiring
variable {J K E : Type} {B : Bundle J (Position J) K E}
  {A : Layout (Position J) K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {xs : List (J × Bank)}
  (n : J × Bank → Nat)

def endRow (B : Bundle J (Position J) K E) (q : State u v) (b : Bank)
    (xs : List (J × Bank)) := (B.run n xs).tail ++ extra q b

theorem lead (B : Bundle J (Position J) K E) (x : J × Bank) (xs : List (J × Bank)) :
    B.run n (x :: xs) = B.before x ::
      ((B.model x.1).exposedCorners x.2 ++ mark n x ++ B.run n xs) := rfl

theorem end_size (B : Bundle J (Position J) K E) (q : State u v) (b : Bank)
    (xs : List (J × Bank)) : 2 ≤ (B.endRow n q b xs).length := by
  rw [endRow,List.length_append]
  exact Nat.le_add_left_of_le (extra_length _ _)

namespace Symbolic
variable (h : B.Symbolic)

include h in
theorem end_omitted (q : State u v) (b : Bank) (x : J × Bank) (xs : List (J × Bank)) :
    (B.endRow n q b (x :: xs)).filter (fun d => ((source q d).corner).isNone) =
      (x :: xs).flatMap (mark n) ++ extra q b := by
  have push := h.omitted n q (x :: xs)
  rw [lead,h.enter,List.filter_cons] at push
  rw [endRow,List.filter_append,extra_omitted,lead,List.tail_cons]
  exact congrArg (· ++ extra q b) push

theorem end_split (q : State u v) (b : Bank) (x : J × Bank) (xs : List (J × Bank))
    (locked : frozen B (x :: xs)) :
    (B.endRow n q b (x :: xs)).Perm
      (xs.map B.before ++ (x :: xs).flatMap (mark n) ++ extra q b) := by
  have p := B.split_run n (x :: xs)
  rw [locked.exposed,lead,List.map_cons,List.cons_append] at p
  rw [endRow,lead,List.tail_cons]
  exact p.cons_inv.append_right _

variable [DecidableEq J] (nd : B.keys.Nodup) {ds : List (Position J)}

include nd in
private theorem locate (m : xs ∈ W.vertices)
    (has : ∃ x ∈ xs, B.before x ∈ ds)
    (onlyHere : ∀ x, B.before x ∈ ds → x ∈ xs) :
    W.atVertex ds = some xs := by
  have uniq := W.atVertices.symm.nodup (nodup_banks _ nd)
  unfold Wiring.atVertex
  cases e : W.vertices.find? _ with
  | none =>
    obtain ⟨x,hx,hit⟩ := has
    exact (List.find?_eq_none.mp e _ m
      (List.any_eq_true.mpr ⟨x,hx,by simpa using hit⟩)).elim
  | some l =>
    have ok := List.find?_some e
    obtain ⟨x,hx,hit⟩ := List.any_eq_true.mp ok
    have a := locate_hidden uniq (List.mem_of_find?_eq_some e) hx
    have b := locate_hidden uniq m (onlyHere x (by simpa using hit))
    exact a.symm.trans b

include h nd

theorem run_locate (m : xs ∈ W.vertices) (len : 2 ≤ xs.length) :
    W.atVertex (B.run n xs) = some xs := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < xs.length))
  exact locate nd m ⟨x,hx,(h.entrance n _ _).mpr hx⟩ (fun _ => (h.entrance n _ _).mp)

theorem end_locate (q : State u v) (b : Bank) {x : J × Bank}
    (m : x :: xs ∈ W.vertices) (len : 2 ≤ (x :: xs).length) :
    W.atVertex (B.endRow n q b (x :: xs)) = some (x :: xs) := by
  rw [List.length_cons] at len
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < xs.length))
  refine locate nd m ⟨y,List.mem_cons_of_mem _ hy,?_⟩ ?_
  · rw [endRow,lead,List.tail_cons]
    exact List.mem_append_left _ (List.mem_append_right _ ((h.entrance n _ _).mpr hy))
  intro z hz
  rcases List.mem_append.mp hz with active | old
  · exact (h.entrance n _ _).mp (List.mem_of_mem_tail active)
  have impossible := extra_home _ _ old
  rw [h.enter] at impossible
  contradiction

end Symbolic
end ConvexOrthogonal.Oracle.Bundle
