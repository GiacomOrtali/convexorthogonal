import ConvexOrthogonal.GeneralBiconnected.RigidOmitted
import ConvexOrthogonal.GeneralBiconnected.RigidVisible

/-! §5.3. Verifying an ordinary skeleton vertex requires only a
partition of its slot names and a length check on the omitted slots.
In particular the verification need not be repeated for each tuple
of frozen port records. -/
namespace ConvexOrthogonal
namespace Oracle.Wiring
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {F : W.Front} {xs : List (J × Bank)}

theorem nodup_banks (js : List J) (h : js.Nodup) : (Seam.incidences js).Nodup := by
  induction js with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    obtain ⟨out,h⟩ := List.nodup_cons.mp h
    rw [Seam.incidences,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨by simp,ih h,?_⟩
    rintro x hx _ hy rfl
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hy
    simp at hx m
    rcases hx with rfl | rfl <;> simp at m <;> exact out (m.symm ▸ hi)

theorem Front.internal (nd : B.keys.Nodup) (m : xs ∈ F.rest)
    (x : J × Bank) (hx : x ∈ xs) : x ≠ W.paths.r ∧ x ≠ W.paths.l := by
  have n := W.atVertices.symm.nodup (nodup_banks _ nd)
  rw [F.eq,List.flatten_cons,List.flatten_cons,List.nodup_append,List.nodup_append] at n
  have t := List.mem_flatten.mpr ⟨_,m,hx⟩
  exact ⟨fun e => n.2.2 _ List.mem_cons_self _ (List.mem_append_right _ t) e.symm,
    fun e => n.2.1.2.2 _ List.mem_cons_self _ t e.symm⟩

def initial (A : Layout D K E) : A.Setting :=
  fun k => ((A.child k).portU,(A.child k).portV)

structure VertexCells [DecidableEq D] (W : Wiring B A)
    (xs : List (J × Bank)) (ds : List D) : Prop where
  split : ds.Perm (xs.flatMap B.visible ++ omitted A ds)
  locate : W.atVertex ds = some xs
  count : (omitted A ds).length = (tailsFrom B A (initial A) xs).length

end Oracle.Wiring

namespace SPQR.Mixed.Template.Prepared
open Oracle Wiring
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  {s : T.layout.Setting} {xs : List (J × Bank)}
  {ds : List T.cells} [DecidableEq T.cells] [DecidableEq E] [DecidableEq J]

omit [DecidableEq T.cells] [DecidableEq E] [DecidableEq J] in
private theorem regroup_rows {X : Type} (a b c d : List X) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

theorem visible_signals (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    (all : ∀ j, j ∈ T.bundle.keys)
    (inner : ∀ x ∈ xs, x ≠ T.wiring.paths.r ∧ x ≠ T.wiring.paths.l)
    (live : xs.flatMap T.bundle.visible ⊆ T.layout.vertices.flatten) :
    (xs.flatMap ((T.wiring.update s (h.uniform s).prescription []).block q (h.signals s))).Perm
      ((xs.flatMap T.bundle.visible).map (name (h.signals s)) ++
        (tailsFrom T.bundle T.layout s xs).map (T.layout.stamp q s)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.flatMap_cons] at live
    have small := ih (fun y m => inner _ (List.mem_cons_of_mem _ m))
      (fun _ m => live (List.mem_append_right _ m))
    obtain ⟨nr,nl⟩ := inner x List.mem_cons_self
    have one : (T.wiring.update s (h.uniform s).prescription []).block q (h.signals s) x =
        (T.bundle.visible x).map (name (h.signals s)) ++
        ((T.bundle.model x.1).tailKeys T.layout s x.2).map (T.layout.stamp q s) := by
      have yes : ∀ t ∈ (T.bundle.model x.1).exposedCorners x.2, h.signals s t = some 1 :=
        fun _ m => h.exposed_pin s (all x.1) m
          (live (List.mem_append_left _ (List.mem_cons_of_mem _ m)))
      rw [Wiring.block,Bundle.visible,List.map_cons,List.cons_append,
        Component.inner_labels _ _ fill h.rows.all _ yes]
      apply congrArg (fun t => t :: _)
      change (if x = T.wiring.paths.r then Sum.inr _ else if x = T.wiring.paths.l then Sum.inr _
        else name (h.signals s) (T.bundle.before x)) = _
      rw [ite_eq_right nr,ite_eq_right nl]
    rw [List.flatMap_cons,one,List.flatMap_cons,List.map_append,tailsFrom,
      List.flatMap_cons,List.map_append]
    exact (small.append_left _).trans (regroup_rows _ _ _ _)

theorem matched_row (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    (all : ∀ j, j ∈ T.bundle.keys) (nd : T.bundle.keys.Nodup)
    {w : T.wiring.Front} (hit : xs ∈ w.rest) (m : ds ∈ T.layout.vertices)
    (cells : T.wiring.VertexCells xs ds) : h.sameRow s xs ds := by
  have live : xs.flatMap T.bundle.visible ⊆ T.layout.vertices.flatten :=
    fun _ e => List.mem_flatten.mpr ⟨_,m,cells.split.mem_iff.mpr (List.mem_append_left _ e)⟩
  have count := cells.count.trans (tailsFrom_length _ _ _ s xs)
  have visible := h.visible_signals fill all (Front.internal nd hit) live
  have split := cells.split.map (name (h.signals s))
  rw [List.map_append,h.omitted_signals fill m cells.locate count] at split
  exact visible.trans split.symm

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal

