import ConvexOrthogonal.GeneralBiconnected.RigidReady
import ConvexOrthogonal.GeneralBiconnected.RotationSolution

/-! §5.6. Reduce the geometric obligations on a rotation machine
to static templates, one per query, mirror and subset. The semantic
invariants used to place the pieces are derived recursively. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Plane.Removal Table Direction
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {H : Plane E}
    {A : Wire D → Frame E → Prop} [DecidableEq E]

namespace Templates
variable [DecidableEq J] {Z : Templates J L d u v} {m : Mirrors D d J}

structure Static (Z : Templates J L d u v) (m : Mirrors D d J)
    (H : Plane E) (F : Wire D → Region E) : Prop where
  poles : ∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y
  wired : m.family.Wired H L u v
  scans : ∀ q h, (Z.scan m q h).Static F

theorem Static.checked (valid : Z.Static m H F) (input : H.Input)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (ih : ∀ j : Wire D, d.Child j.1 → Situated H L F A j) :
    Z.Checked m H F :=
  ⟨valid.poles,valid.wired,fun q h =>
    (valid.scans q h).grounded valid.wired input ih poles uv⟩

end Templates

namespace LocalOrder
variable [DecidableEq J]

def Static (p : LocalOrder J L d u v) (z : p.Builder) (H : Plane E) (F : Wire D → Region E) : Prop :=
  match p with
  | .basic g => g.Wired
  | .rigid m => Templates.Static z m H F

theorem Static.checked {p : LocalOrder J L d u v} {z : p.Builder}
    (valid : p.Static z H F) (input : H.Input)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (ih : ∀ j : Wire D, d.Child j.1 → Situated H L F A j) :
    p.Checked z H F := by
  cases p with
  | basic _ => exact valid
  | rigid m =>
    change Templates.Static z m H F at valid
    exact valid.checked input poles uv ih

end LocalOrder

namespace Rotations
variable {K : N → Type} [∀ i, DecidableEq (K i)] {R : Rotations K D L}
    {ns : List N} {all : ∀ n, n ∈ ns} {Z : R.Builders} {ts : List (Trial D)}

structure Static (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (Z : R.Builders) (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (R i).Static (Z i) H (R.regions ns all)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Static
variable (z : R.Static ns all Z H ts) (input : Input H)
include z input

theorem invariant (i : Wire D) :
    (R i).Checked (Z i) H (R.regions ns all) ∧
    Situated H L (R.regions ns all) (R.frames ns all) i := by
  have ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j :=
    fun j hj => (invariant j).2
  have check := (z.localData i).checked input z.poles (z.poles i) ih
  have a := (R i).aligned (Z i) (sub := R.views ns all) check input ih
  rw [← R.equation ns all i] at a
  exact ⟨check,(Op.aligned a input.part z.poles (z.poles i) ih).2⟩
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem setup : R.Setup ns all Z H ts :=
  ⟨z.poles,fun i => (z.invariant input i).1,z.darts,z.root⟩

theorem optimum [DecidableEq (Direction D.tree)] (ext : ∀ t ∈ ts, External.MixedOrders H R ns all t)
    (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    (R.machine Z).solve s order ts = familyCost (Embeds H) :=
  (z.setup input).cost input ext s ok nd full

end Static
end Rotations
end ConvexOrthogonal.SPQR

