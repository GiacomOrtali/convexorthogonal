import ConvexOrthogonal.GeneralBiconnected.OraclePrescribeIndex
import ConvexOrthogonal.GeneralBiconnected.OracleSolver

/-! §5.3, paid angular positions. The two sides of each chain are
present on the skeleton walks, so each paid pair really has both of
its corners in the inventory. No independent occurrence certificate is
needed for a chain. -/

namespace ConvexOrthogonal.Oracle.Wiring
open Seam
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v}

private theorem slot_cycle {P : Sites J D K} {x : J × Bank} {a : Atom D K} {xs}
    (m : a ∈ P.block x) (h : x ∈ xs) : a ∈ P.cycle xs :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_cons_of_mem _ m⟩

private theorem slot_path {P : Sites J D K} {x y : J × Bank} {a : Atom D K} {xs}
    (m : a ∈ P.block x) (h : x ∈ y :: xs) : a ∈ P.path y xs := by
  rcases List.mem_cons.mp h with rfl | hm
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ (slot_cycle m hm)

theorem listed_slot (W : Wiring B A) (q : State u v) {j : J} (hj : j ∈ B.keys)
    {b : Bank} {a : Atom D K} (ha : a ∈ (B.model j).material.slots b) :
    ∃ l ∈ A.rows q, a ∈ l.2 := by
  have hm : (j,b) ∈ (W.paths.outer :: W.inner).flatten :=
    W.onWalks.mem_iff.mpr (List.mem_flatMap.mpr ⟨j,hj,by cases b <;> simp⟩)
  have slot : a ∈ B.sites.block (j,b) := ha
  rcases List.mem_append.mp (show (j,b) ∈ W.paths.outer ++ W.inner.flatten from hm)
    with path | face
  · rcases List.mem_append.mp path with hr | hl
    · refine ⟨A.rightRow q,by simp [Layout.rows],?_⟩
      change a ∈ A.right
      rw [← W.right]
      exact slot_path slot hr
    · refine ⟨A.leftRow q,List.mem_cons_self,?_⟩
      change a ∈ A.left
      rw [← W.left]
      exact slot_path slot hl
  · obtain ⟨xs,hxs,m⟩ := List.mem_flatten.mp face
    exact ⟨(.cycle .I,B.sites.cycle xs),by simp [Layout.rows,W.faces _ hxs],slot_cycle slot m⟩

theorem retained (W : Wiring B A) (rows : A.Indexed q)
    (paid : (B.keys.flatMap (fun j => (B.model j).paid)).Perm A.paid) : A.PaidRetained := by
  intro z hz
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp (paid.mem_iff.mpr hz)
  have left : Sum.inl z.1 ∈ (B.model j).material.slots .left := by
    cases e : B.model j with
    | frozen | lens => simp [e,Component.paid] at mem
    | chain =>
      rw [e] at mem
      exact List.mem_map.mpr ⟨z.1,List.mem_map.mpr ⟨z,List.mem_of_mem_drop mem,rfl⟩,rfl⟩
  have right : Sum.inl z.2 ∈ (B.model j).material.slots .right := by
    cases e : B.model j with
    | frozen | lens => simp [e,Component.paid] at mem
    | chain =>
      rw [e] at mem
      exact List.mem_map.mpr ⟨z.2,List.mem_reverse.mpr
        (List.mem_map.mpr ⟨z,List.mem_of_mem_drop mem,rfl⟩),rfl⟩
  obtain ⟨_,hl,ml⟩ := W.listed_slot q hj left
  obtain ⟨_,hr,mr⟩ := W.listed_slot q hj right
  exact ⟨(rows.corner hl ml).1,(rows.corner hr mr).1⟩

end ConvexOrthogonal.Oracle.Wiring
