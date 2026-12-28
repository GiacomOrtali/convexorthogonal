import ConvexOrthogonal.SeriesParallel.Gates
import ConvexOrthogonal.SeriesParallel.TraversalOrder

/-!
§4.5 le:all-tables. Instantiate the two sweeps with the wires already
present in the instructions. Either pole order suffices at each step.
-/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    {d : Direction D.tree} {u v : PoleSpec (Dart E)}

namespace Gate

def inputs (g : Gate D L d u v) : List (Direction D.tree) := by
  cases g with
  | edge => exact []
  | series _ p _ | both _ p _ => exact [p.x.1,p.y.1]
  | six _ p _ => exact [p.x.1,p.y.1,p.z.1]

theorem inputs_spec (g : Gate D L d u v) (c : Direction D.tree) :
    c ∈ g.inputs ↔ d.Child c := by
  cases g with
  | edge a eq _ _ =>
    simp only [inputs,List.not_mem_nil,false_iff]
    intro h
    exact h.2 (D.leaf a.1 _ _ (by rw [eq,← h.1]; exact D.tree.symm c.edge)
      (by rw [eq]; exact d.edge))
  | series _ p _ | both _ p _ =>
    simp [inputs]
    refine ⟨?_,p.all c⟩
    rintro (rfl|rfl)
    · exact p.cx
    · exact p.cy
  | six _ p _ =>
    simp [inputs]
    refine ⟨?_,p.all c⟩
    rintro (rfl|rfl|rfl)
    · exact p.cx
    · exact p.cy
    · exact p.cz

theorem inputs_nd (g : Gate D L d u v) : g.inputs.Nodup := by
  cases g with
  | edge => exact List.nodup_nil
  | series _ p _ | both _ p _ => simp [inputs,p.ne]
  | six _ p _ => simp [inputs,p.xy,p.xz,p.yz]

theorem inputs_length (g : Gate D L d u v) : g.inputs.length ≤ 3 := by
  cases g <;> simp [inputs]

end Gate

def Instructions.traversal (I : Instructions D L) : Traversal D.tree where
  children d := (I (d,false)).inputs
  exact_children d := (I (d,false)).inputs_spec
  distinct d := (I (d,false)).inputs_nd

theorem Instructions.bounded (I : Instructions D L) (d : Direction D.tree) :
    (I.traversal.children d).length ≤ 3 :=
  (I (d,false)).inputs_length

end ConvexOrthogonal.SPQR
