import ConvexOrthogonal.GeneralBiconnected.ContextBlockCarry

/-! §4.1 le:21(b). Grouping the darts of the pieces into exposed
blocks and hidden rows, before any choice of skeleton orders. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E J : Type} {G : Plane E} {s : Shape E} {i : Item E}

theorem grouping (S : Seam J E) (f : J × Bank → List (Dart E))
    (g : J → List (List (Dart E)))
    (per : ∀ j, (f (j,.right) ++ f (j,.left) ++ (g j).flatten).Perm
      (darts (S.item j).1.edges)) :
    (darts S.edges).Perm ((S.keys.flatMap g).flatten ++ (incidences S.keys).flatMap f) := by
  apply List.Perm.trans _ List.perm_append_comm
  symm
  unfold edges
  induction S.keys with
  | nil => exact .refl _
  | cons j ks ih =>
    let t := (incidences ks).flatMap f
    let a := f (j,Bank.right) ++ f (j,Bank.left)
    let b := (g j).flatten
    let c := (ks.flatMap g).flatten
    have swap : (a ++ t ++ (b ++ c)).Perm (a ++ b ++ (t ++ c)) := by
      simpa only [List.append_assoc] using
        (((List.perm_append_comm (l₁:=t) (l₂:=b)).append_right c).append_left a)
    have step := swap.trans ((per j).append ih)
    simpa only [incidences,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.flatten_append,List.append_assoc,darts,a,b,c,t] using step

namespace Disk
variable (A : Disk G i) (D : Drawing G s) [DecidableEq E]

noncomputable def star (x : Key i × Bank) : List (Dart E) :=
  match x.2 with
  | .left => (A.arm D x.1).V.darts
  | .right => (A.arm D x.1).U.darts

noncomputable def hidden := (pieces D i).keys.flatMap (fun j => (A.arm D j).others)
noncomputable def facesIn (D : Drawing G s) (i : Item E) :=
  (pieces D i).keys.flatMap (fun j => ((pieces D i).item j).1.inner)

theorem cover (x : Key i × Bank) : x ∈ incidences (pieces D i).keys := by
  rcases x with ⟨j,b⟩
  exact List.mem_flatMap.mpr ⟨j,all D j,by cases b <;> simp⟩

omit [DecidableEq E] in
theorem carried (j : Key i) :
    G.Carried (piece D i j).1 (A.arm D j).left (A.arm D j).right := by
  cases j with
  | none =>
    change G.Carried i.1 A.cut.left A.cut.right
    rw [A.left,A.right]
    exact A.carry
  | some e => exact ⟨D.single_path _,D.single_path _,fun _ m => nomatch m⟩

theorem dartOrder (D : Drawing G s) (i : Item E) :
    (darts G.edges).Perm (darts (pieces D i).edges) := (edges D i).symm.flatMap_right _

theorem hidden_ne (l) (hl : l ∈ A.hidden D) : l ≠ [] := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hl
  have v := ((pieces D i).item j).2.sectors l
    ((A.arm D j).U.split.mem_iff.mpr (List.mem_cons_of_mem _
      ((A.arm D j).split.mem_iff.mpr (List.mem_cons_of_mem _ m))))
  rintro rfl
  simp at v

theorem faces_ne (l) (hl : l ∈ facesIn D i) : l ≠ [] := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hl
  have v := (((pieces D i).item j).2.internal l m).2.1
  rintro rfl
  change (0 : ℤ) = 4 at v
  contradiction

theorem stars :
    ∃ vs : List (List (Key i × Bank)), vs.flatten.Perm (incidences (pieces D i).keys) ∧
      SameRows G.vertices (vs.map (List.flatMap (A.star D)) ++ A.hidden D) := by
  have h := grouping (pieces D i) (A.star D) (fun j => (A.arm D j).others)
    (fun j => (A.arm D j).vertices)
  refine Packing.extract_with_hidden
    (D.part.vertices.symm.nodup (darts_nodup _ D.part.unique))
    (D.part.vertices.trans ((dartOrder D i).trans h)) (A.hidden_ne D) ?_ (cover D) ?_ ?_
  · intro l m
    obtain ⟨j,_,ml⟩ := List.mem_flatMap.mp m
    exact whole D _ (A.carried D j) (A.orders D j) ml (A.hidden_ne D _ m)
  · rintro ⟨j,b⟩; cases b <;> exact List.cons_ne_nil _ _
  · rintro ⟨j,b⟩
    have both := blocks D _ (A.carried D j) (A.orders D j)
    cases b
    · exact both.2
    · exact both.1

include A in
theorem walks :
    ∃ ws : List (List (Key i × Bank)), ws.flatten.Perm (incidences (pieces D i).keys) ∧
      SameRows (G.outer :: G.inner) (ws.map (pieces D i).walk ++ facesIn D i) := by
  let S := pieces D i
  have per (j) : ((S.route (j,.right)).darts ++ (S.route (j,.left)).darts ++
      (S.item j).1.inner.flatten).Perm (darts (S.item j).1.edges) := by
    have h := (S.item j).2.partition.walks
    rw [List.flatten_cons,(S.item j).2.cut] at h
    exact h
  have h := grouping S (fun x => (S.route x).darts) (fun j => (S.item j).1.inner) per
  refine Packing.extract_with_hidden
    (D.part.walks.symm.nodup (darts_nodup _ D.part.unique))
    (D.part.walks.trans ((dartOrder D i).trans h)) (faces_ne D) ?_ (cover D) ?_ ?_
  · intro l m
    obtain ⟨j,_,ml⟩ := List.mem_flatMap.mp m
    exact (A.carried D j).inner _ ml
  · intro x; exact List.cons_ne_nil _ _
  · rintro ⟨j,b⟩
    have both := A.carried D j
    rw [A.arm_left D j,A.arm_right D j] at both
    cases b
    · exact both.left
    · exact both.right

end Disk
end ConvexOrthogonal.Oracle.Seam
