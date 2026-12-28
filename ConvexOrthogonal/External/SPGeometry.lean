import ConvexOrthogonal.External.Geometry
import ConvexOrthogonal.SeriesParallel.SPRotations

/-! §4.5 th:28, geometric interpretation of feasibility and optimality.
The hypotheses are the external characterization at each fixed rotation
and the rotation part of le:spqr for the supplied normalized tree. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} {I : Instructions D L} {ns : List N} {all : ∀ n, n ∈ ns}
  {ts : List (Trial D)} {order : List (Direction D.tree)}

def DrawCost (H : Plane E) (M : Plane E → Geometry E X) (k : Nat) :=
  ∃ G, Embeds H G ∧ ∃ s, Representation G (M G) s ∧ G.cost s = k

variable [DecidableEq (Direction D.tree)] [DecidableEq E]
  (h : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
  (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
  {M : Plane E → Geometry E X}
  (ht : ∀ G, Embeds H G → Tamassia G (M G))
  (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include h lay ext ok nd full ht hc

theorem th_28 (three : Bool) :
    I.solve three order ts = minimum (DrawCost H M) := by
  rw [Instructions.th_28_cost h lay ext ok nd full,familyCost]
  apply congrArg minimum
  funext k
  apply propext
  constructor
  · rintro ⟨G,pg,s,hs,w⟩
    exact ⟨G,pg,s,(criteria (ht _ pg) (hc _ pg) _ true).mpr hs,w⟩
  · rintro ⟨G,pg,s,hs,w⟩
    exact ⟨G,pg,s,(criteria (ht _ pg) (hc _ pg) _ true).mp hs,w⟩

theorem th_28_optimum (three : Bool) (k : Nat) :
    I.solve three order ts = some k ↔
      DrawCost H M k ∧ ∀ n, DrawCost H M n → k ≤ n := by
  rw [th_28 h lay ext ok nd full ht hc,minimum_some]

theorem th_28_infeasible (three : Bool) :
    I.solve three order ts = none ↔ ¬∃ k, DrawCost H M k := by
  rw [th_28 h lay ext ok nd full ht hc,minimum_none]

end ConvexOrthogonal.External
