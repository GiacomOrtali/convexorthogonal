import ConvexOrthogonal.GeneralBiconnected.ContextGrouping

/-! §4.1 le:21(b). The outer walk cannot be one of the
hidden rows: the sectors away from the cuts and the bends
make every hidden row an internal face of rotation four. -/
namespace ConvexOrthogonal.Oracle.Seam.Disk
open Plane
variable {E : Type} {G : Plane E} {s : Shape E} {i : Item E}

structure Inherited (i : Item E) (s : Shape E) : Prop where
  bends : ∀ e ∈ i.1.edges, i.2.shape.bends e = s.bends e
  turns : ∀ d : Dart E, d.1 ∈ i.1.edges → d ≠ i.2.left.start → d ≠ i.2.right.start →
    i.2.shape.sector d = s.sector d

variable (D : Drawing G s) [DecidableEq E] (h : Inherited i s)
include h

theorem inherited_bends (j) (e) (m : e ∈ ((pieces D i).item j).1.edges) :
    ((pieces D i).item j).2.shape.bends e = s.bends e := by
  cases j
  · exact h.bends _ m
  · rfl

theorem inherited_turns (j) (d : Dart E) (m : d.1 ∈ ((pieces D i).item j).1.edges)
    (l : d ≠ ((pieces D i).item j).2.left.start)
    (r : d ≠ ((pieces D i).item j).2.right.start) :
    ((pieces D i).item j).2.shape.sector d = s.sector d := by
  cases j
  · exact h.turns _ m l r
  · rfl

theorem no_hidden_outer {l : List (Dart E)} (m : l ∈ facesIn D i) :
    ¬G.outer.IsRotated l := by
  let S := pieces D i
  have own (e : E) : e ∈ (S.item (S.owner e)).1.edges := by
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp ((edges D i).mem_iff.mpr (D.complete e))
    rw [S.home j _ mem]
    exact mem
  have read : (S.readback s).shape = s :=
    readback_shape (S:=S) (p:=s) (fun e => inherited_bends D h _ _ (own e))
      (fun d => inherited_turns D h _ d (own _))
  obtain ⟨j,_,ml⟩ := List.mem_flatMap.mp m
  have good := (S.readback s).unchanged j ml
  rw [read] at good
  have pos : rot (s.boundary l) = 4 := good.1
  have neg : rot (s.boundary G.outer) = -4 :=
    (D.good.2 (.O,G.outer) (by simp [faces])).1
  intro eq
  obtain ⟨a,b,u,v⟩ := Outer.split_rotation eq
  rw [u,Shape.boundary_append,rot_append] at neg
  rw [v,Shape.boundary_append,rot_append] at pos
  omega

end ConvexOrthogonal.Oracle.Seam.Disk
