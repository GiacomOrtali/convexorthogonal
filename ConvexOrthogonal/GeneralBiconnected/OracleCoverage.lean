import ConvexOrthogonal.GeneralBiconnected.OracleReadout
import ConvexOrthogonal.GeneralBiconnected.OracleCompress

/-! §5.3. The rows of the layout exhaust the two expanded walks,
the expanded skeleton faces, the artificial quadrilaterals and the
inactive rows. Consequently all gadget cells and all sectors between
successive blocks have distinct names. In particular a chain and a
lens cannot compete for the same sector. -/

namespace ConvexOrthogonal.Oracle
open Seam
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E}
  {u v : PoleSpec (Dart E)} {q : State u v}

private theorem interchange {X : Type} (a b c d : List X) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

namespace Component

def extra : Component D K E → List (List (Atom D K))
  | .lens x => [x.cells.inner.map Sum.inl]
  | _ => []

private def exposed (m : Component D K E) :=
  m.material.slots .right ++ m.material.slots .left

private def frozenSlots : Component D K E → List (Atom D K)
  | .frozen k => [.inr (k,.right),.inr (k,.left)]
  | _ => []

private theorem count (m : Component D K E) :
    (m.exposed ++ m.extra.flatten).Perm (m.cells.map Sum.inl ++ m.frozenSlots) := by
  cases m with
  | frozen => exact .refl _
  | chain x =>
    simp only [exposed,material,Material.slots,extra,List.flatten_nil,List.append_nil,
      cells,List.map_append,frozenSlots]
    exact List.perm_append_comm
  | lens x =>
    have h := (LensCells.cells_perm x.cells).symm.map (Sum.inl (β:=K × Bank))
    simp only [List.map_append,List.append_assoc] at h
    simp only [exposed,material,Material.slots,extra,List.flatten_cons,List.flatten_nil,
      List.append_nil,cells,frozenSlots]
    exact List.perm_append_comm.trans ((List.perm_append_comm.append_left _).trans h)

end Component

namespace Bundle

private theorem regroup (B : Bundle J D K E) :
    ((incidences B.keys).flatMap B.sites.block ++
      (B.keys.flatMap (fun j => (B.model j).extra)).flatten).Perm
      (B.cells.map Sum.inl ++ B.keys.flatMap (fun j => (B.model j).frozenSlots)) := by
  unfold cells
  induction B.keys with
  | nil => exact .refl _
  | cons j js ih =>
    have first :
        (incidences (j :: js)).flatMap B.sites.block =
          (B.model j).exposed ++ (incidences js).flatMap B.sites.block := by
      simp only [incidences,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
        List.append_nil]
      rfl
    rw [first,List.flatMap_cons,List.flatten_append,List.flatMap_cons,List.flatMap_cons,
      List.map_append]
    exact (interchange _ _ _ _).trans
      (((B.model j).count.append ih).trans (interchange _ _ _ _))

end Bundle

namespace Sites

private theorem split_cycle (P : Sites J D K) (xs : List (J × Bank)) :
    (P.cycle xs).Perm (xs.flatMap P.block ++ (xs.map P.before).map Sum.inl) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [cycle,List.flatMap_cons,entry,List.cons_append,List.flatMap_cons,List.map_cons,
      List.map_cons,List.append_assoc]
    exact ((ih.append_left (P.block x)).cons _).trans (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_middle.symm)

private theorem split_path (P : Sites J D K) (x : J × Bank) (xs : List (J × Bank)) :
    (P.path x xs).Perm ((x :: xs).flatMap P.block ++ (xs.map P.before).map Sum.inl) := by
  rw [path,List.flatMap_cons,List.append_assoc]
  exact (P.split_cycle xs).append_left _

private theorem split_faces (P : Sites J D K) (ls : List (List (J × Bank))) :
    (ls.map P.cycle).flatten.Perm
      (ls.flatten.flatMap P.block ++ (ls.flatten.map P.before).map Sum.inl) := by
  induction ls with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,
      List.map_append,List.map_append]
    exact ((P.split_cycle x).append ih).trans (interchange _ _ _ _)

end Sites

namespace Wiring
variable {W : Wiring B A}

/-- There is no entering sector before the first block of either open walk. -/
def joins (W : Wiring B A) := W.paths.rs ++ W.paths.ls ++ W.inner.flatten

def CoversFaces (W : Wiring B A) :=
  A.inner.Perm (W.inner.map B.sites.cycle ++ B.keys.flatMap (fun j => (B.model j).extra))

private theorem split_old (W : Wiring B A) :
    (A.right ++ A.left ++ (W.inner.map B.sites.cycle).flatten).Perm
      ((incidences B.keys).flatMap B.sites.block ++ (W.joins.map B.before).map Sum.inl) := by
  have a := B.sites.split_path W.paths.r W.paths.rs
  have b := B.sites.split_path W.paths.l W.paths.ls
  have c := B.sites.split_faces W.inner
  rw [W.right] at a
  rw [W.left] at b
  have h := (((a.append b).trans (interchange _ _ _ _)).append c).trans (interchange _ _ _ _)
  have f := W.onWalks.flatMap_right B.sites.block
  rw [List.flatten_cons,Routes.outer,List.flatMap_append,List.flatMap_append] at f
  simp only [joins,List.map_append]
  exact h.trans (f.append_right _)

private theorem row_eq (A : Layout D K E) (q : State u v) :
    (A.rows q).flatMap Prod.snd = A.left ++ A.right ++ A.inner.flatten ++ A.inactive.flatten := by
  simp [Layout.rows,Layout.leftRow,Layout.rightRow,List.flatMap_map]

theorem CoversFaces.distinct (h : W.CoversFaces) (idx : A.Indexed q) :
    (B.cells ++ W.joins.map B.before).Nodup := by
  apply LensCells.row_cells idx (rest := B.keys.flatMap (fun j => (B.model j).frozenSlots) ++
    A.inactive.flatten)
  have first := (List.perm_append_comm (l₁:=A.left) (l₂:=A.right)).append
    (List.Perm.flatten h)
  rw [List.flatten_append,← List.append_assoc] at first
  have lem {X : Type} (a b c : List X) : (a ++ b ++ c).Perm (a ++ c ++ b) := by
    simpa only [List.append_nil] using (interchange a b c [])
  have old := W.split_old.append_right (B.keys.flatMap (fun j => (B.model j).extra)).flatten
  have all := old.trans ((lem _ _ _).trans ((B.regroup.append_right _).trans (lem _ _ _)))
  rw [row_eq,List.map_append]
  simpa only [List.append_assoc] using (first.trans all).append_right A.inactive.flatten

end Wiring
end ConvexOrthogonal.Oracle
