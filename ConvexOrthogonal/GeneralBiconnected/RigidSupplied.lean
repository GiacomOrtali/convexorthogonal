import ConvexOrthogonal.GeneralBiconnected.RigidSupply

/-! §5.6. Sufficient input conditions for a rotation machine using
the template lists. At rigid nodes the external order condition is
needed for the marked graph of each lens used by a supplied kit. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Plane.Removal Table Direction
variable {N E V J : Type} {K : N → Type} {D : Data N E V} {L : Ports D}
    {d : Direction D.tree} {u v : PoleSpec (Dart E)} {H : Plane E}
    {R : Rotations K D L} {ns : List N} {all : ∀ n, n ∈ ns}
    [DecidableEq E]

namespace LocalOrder
variable [DecidableEq J]

def Supplied (p : LocalOrder J L d u v) (z : p.Builder) (H : Plane E)
    (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns) : Prop :=
  match p with
  | .basic g => g.Wired
  | .rigid m =>
    (∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y) ∧
    m.family.Wired H L u v ∧
    ∀ q h, (Templates.scan z m q h).Supplied R ns all

theorem Supplied.assembled {p : LocalOrder J L d u v} {z : p.Builder}
    (valid : p.Supplied z H R ns all) (input : H.Input)
    (ih : ∀ j : Wire D, d.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j) :
    p.Assembled z H (R.regions ns all) := by
  cases p with
  | basic _ => exact valid
  | rigid m =>
    obtain ⟨poles,wired,scans⟩ := valid
    exact ⟨poles,wired,fun q h => (scans q h).assembled input ih⟩

end LocalOrder

namespace Rotations
variable [∀ i, DecidableEq (K i)] {Z : R.Builders} {ts : List (Trial D)}

structure Supplied (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (Z : R.Builders) (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (R i).Supplied (Z i) H R ns all
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Supplied
variable (z : R.Supplied ns all Z H ts) (input : Input H)
include z input

theorem invariant (i : Wire D) :
    (R i).Assembled (Z i) H (R.regions ns all) ∧
    Situated H L (R.regions ns all) (R.frames ns all) i := by
  have ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j :=
    fun j hj => (invariant j).2
  have data := (z.localData i).assembled input ih
  have check := (data.static input ih).checked input z.poles (z.poles i) ih
  have a := (R i).aligned (Z i) (sub := R.views ns all) check input ih
  rw [← R.equation ns all i] at a
  exact ⟨data,(Op.aligned a input.part z.poles (z.poles i) ih).2⟩
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem assembled : R.Assembled ns all Z H ts :=
  ⟨z.poles,fun i => (z.invariant input i).1,z.darts,z.root⟩

theorem setup : R.Setup ns all Z H ts := (z.assembled input).setup input

theorem optimum [DecidableEq (Direction D.tree)] (ext : ∀ t ∈ ts, External.MixedOrders H R ns all t)
    (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    (R.machine Z).solve s order ts = familyCost (Embeds H) :=
  (z.setup input).cost input ext s ok nd full

end Supplied
end Rotations
end ConvexOrthogonal.SPQR

