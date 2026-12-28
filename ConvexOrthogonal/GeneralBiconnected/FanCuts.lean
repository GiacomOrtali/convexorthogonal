import ConvexOrthogonal.SeriesParallel.FanMeet
import ConvexOrthogonal.GeneralBiconnected.CutPorts

/-! §2 de:5. The same real graph and same endpoint labels are
valid for all cuts of the new tree, including the new references.
In particular the cut specification of §4 can be used after the
replacement without new intersection assumptions. -/
namespace ConvexOrthogonal.SPQR.Cycles
open ConvexOrthogonal.Boundary
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {H : Plane E}
    [DecidableEq N] {i : N} {k l : Fin (C.fan.extra i + 1)}
    (p : k.val+1 = l.val)

omit [DecidableEq N] in
include p in
theorem different : C.vertex i 0 ≠ C.vertex i (k.val+2) := by
  intro eq
  have g := C.split_sizes p
  have := C.simple i (C.nonsingle p) 0 (k.val+2) (by omega) (by omega) eq
  omega

include p in
theorem new_intersection (c : Cuts D H) (v : V) :
    Vertex D.endpoints (C.refineData.expansion ⟨i,k⟩ ⟨i,l⟩) v ∧
    Vertex D.endpoints (C.refineData.expansion ⟨i,l⟩ ⟨i,k⟩) v ↔
      Pole (C.vertex i 0,C.vertex i (k.val+2)) v := by
  have g := C.split_sizes p
  rw [funext (fun e => propext (C.initial_interval p e)),
    funext (fun e => propext (C.final_interval p e))]
  exact C.intersection (C.nonsingle p) (fun a b e => c.common ⟨a,b,e⟩)
    (by omega) (by omega) v

theorem cuts (c : Cuts D H) : Cuts C.refineData H where
  input := c.input
  vertices := c.vertices
  distinct d := by
    rcases d with ⟨x,y,h⟩
    change (C.refineData.poles x y).1 ≠ (C.refineData.poles x y).2
    change C.fan.Adj D.tree x y at h
    cases h with
    | across i j e =>
      rw [C.old_poles e]
      exact c.distinct ⟨i,j,e⟩
    | along i k l e =>
      rcases e with u|u
      · rw [(C.new_poles u).1]
        exact C.different u
      · rw [(C.new_poles u).2]
        exact C.different u
  common d v := by
    rcases d with ⟨x,y,h⟩
    change Vertex D.endpoints (C.refineData.expansion x y) v ∧
      Vertex D.endpoints (C.refineData.expansion y x) v ↔ Pole (C.refineData.poles x y) v
    change C.fan.Adj D.tree x y at h
    cases h with
    | across i j e =>
      rw [C.old_poles e,funext (fun f => propext (C.old_side e f)),
        funext (fun f => propext (C.old_side (D.tree.symm e) f))]
      exact c.common ⟨i,j,e⟩ v
    | along i k l e =>
      rcases e with u|u
      · rw [(C.new_poles u).1]
        exact C.new_intersection u c v
      · rw [(C.new_poles u).2,and_comm]
        exact C.new_intersection u c v

end ConvexOrthogonal.SPQR.Cycles
