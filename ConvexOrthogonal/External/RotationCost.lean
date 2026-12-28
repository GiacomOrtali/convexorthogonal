import ConvexOrthogonal.GeneralBiconnected.RotationSolution
import ConvexOrthogonal.External.MixedGeometry

/-! §5.4. Geometric optimization from the two passes on local rotations. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Mixed SPQR.Direction Plane Plane.Removal Table Finset
variable {N E V X : Type} {D : Data N E V} {L : Ports D} {K : N → Type}
    {H : Plane E} {R : Rotations K D L} {Z : R.Builders}
    {ts : List (Trial D)} {ns : List N} {all : ∀ n, n ∈ ns}
    [DecidableEq (Direction D.tree)] [DecidableEq E] [∀ i, DecidableEq (K i)]
    (input : Input H) (z : R.Setup ns all Z H ts)
    (ext : ∀ t ∈ ts, MixedOrders H R ns all t)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include input z ext ht hc

theorem rotation_cost (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    (R.machine Z).solve s order ts = minimum (DrawCost H M) := by
  rw [z.cost input ext s ok nd full,familyCost]
  apply congrArg minimum
  funext k
  apply propext
  constructor
  · rintro ⟨G,pg,r,hr,w⟩
    exact ⟨G,pg,r,(criteria (ht _ pg) (hc _ pg) _ true).mpr hr,w⟩
  · rintro ⟨G,pg,r,hr,w⟩
    exact ⟨G,pg,r,(criteria (ht _ pg) (hc _ pg) _ true).mp hr,w⟩

theorem rotation_optimum (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) (b : Nat) :
    (R.machine Z).solve s order ts = some b ↔ DrawCost H M b ∧ ∀ n, DrawCost H M n → b ≤ n := by
  rw [rotation_cost input z ext ht hc s ok nd full,minimum_some]

theorem rotation_infeasible (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    (R.machine Z).solve s order ts = none ↔ ¬∃ n, DrawCost H M n := by
  rw [rotation_cost input z ext ht hc s ok nd full,minimum_none]

end ConvexOrthogonal.External
