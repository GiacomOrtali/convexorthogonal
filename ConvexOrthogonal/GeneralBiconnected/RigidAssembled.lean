import ConvexOrthogonal.GeneralBiconnected.RigidValid
import ConvexOrthogonal.GeneralBiconnected.RigidCompiled

/-! §5.6. A machine with templates specified by their unpriced
component lists, vertex checks and marked rotations. The input
provides no inventory certificate parameterized by lens prices. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Plane.Removal Table Direction
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {H : Plane E}
    {A : Wire D → Frame E → Prop} [DecidableEq E]

namespace LocalOrder
variable [DecidableEq J]

def Assembled (p : LocalOrder J L d u v) (z : p.Builder) (H : Plane E)
    (F : Wire D → Region E) : Prop :=
  match p with
  | .basic g => g.Wired
  | .rigid m =>
    (∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y) ∧
    m.family.Wired H L u v ∧
    ∀ q h, (Templates.scan z m q h).Assembled F

theorem Assembled.static {p : LocalOrder J L d u v} {z : p.Builder}
    (valid : p.Assembled z H F) (input : H.Input)
    (ih : ∀ j : Wire D, d.Child j.1 → Situated H L F A j) :
    p.Static z H F := by
  cases p with
  | basic _ => exact valid
  | rigid m =>
    obtain ⟨poles,wired,scans⟩ := valid
    exact ⟨poles,wired,fun q h => (scans q h).static input ih⟩

end LocalOrder

namespace Rotations
variable {K : N → Type} [∀ i, DecidableEq (K i)] {R : Rotations K D L}
    {ns : List N} {all : ∀ n, n ∈ ns} {Z : R.Builders} {ts : List (Trial D)}

structure Assembled (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (Z : R.Builders) (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (R i).Assembled (Z i) H (R.regions ns all)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Assembled
variable (z : R.Assembled ns all Z H ts) (input : Input H)
include z input

theorem invariant (i : Wire D) :
    (R i).Static (Z i) H (R.regions ns all) ∧
    Situated H L (R.regions ns all) (R.frames ns all) i := by
  have ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j :=
    fun j hj => (invariant j).2
  have localData := (z.localData i).static input ih
  have check := localData.checked input z.poles (z.poles i) ih
  have a := (R i).aligned (Z i) (sub := R.views ns all) check input ih
  rw [← R.equation ns all i] at a
  exact ⟨localData,(Op.aligned a input.part z.poles (z.poles i) ih).2⟩
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem static : R.Static ns all Z H ts :=
  ⟨z.poles,fun i => (z.invariant input i).1,z.darts,z.root⟩

theorem setup : R.Setup ns all Z H ts := (z.static input).setup input

end Assembled
end Rotations
end ConvexOrthogonal.SPQR

