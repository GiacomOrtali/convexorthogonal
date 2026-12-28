import ConvexOrthogonal.GeneralBiconnected.RotationMachine

/-! §5.6 th:general-variable-embedding. No externally supplied
family of partial representations or frame invariant. Generate
these predicates from the actual local orders. -/
namespace ConvexOrthogonal.SPQR.Rotations
open Mixed Plane Plane.Removal Table Direction
variable {N E V : Type} {K : N → Type} {D : Data N E V} {L : Ports D}
    (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)

abbrev Builders := ∀ i, (R i).Builder

noncomputable def regions (i) := (R.views ns all i).region
noncomputable def frames (i) := (R.views ns all i).frames

variable [DecidableEq E] [∀ i, DecidableEq (K i)] (Z : R.Builders)

def machine : Machine K D L := fun i => (R i).compile (Z i)

structure Setup (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (Z : R.Builders) (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (R i).Checked (Z i) H (R.regions ns all)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Setup
variable {R ns all Z} {H : Plane E} {ts : List (Trial D)}
    (z : R.Setup ns all Z H ts) (input : Input H)
include z input

theorem local_step (i : Wire D)
    (ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j) :
    ((R.machine Z).program i).Aligned H (R.regions ns all) (R.frames ns all)
      (R.regions ns all i) (R.frames ns all i) := by
  have a := (R i).aligned (Z i) (sub := R.views ns all) (z.localData i) input ih
  rw [← R.equation ns all i] at a
  exact a

theorem invariant (i : Wire D) :
    ((R.machine Z).program i).Aligned H (R.regions ns all) (R.frames ns all)
      (R.regions ns all i) (R.frames ns all i) ∧
    Situated H L (R.regions ns all) (R.frames ns all) i := by
  have ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j :=
    fun j hj => (invariant j).2
  have a := z.local_step input i ih
  exact ⟨a,(Op.aligned a input.part z.poles (z.poles i) ih).2⟩
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem layout :
    (R.machine Z).program.Layout H (R.regions ns all) (R.frames ns all) ts :=
  ⟨z.poles,fun i => (z.invariant input i).1,z.darts,z.root⟩

variable [DecidableEq (Direction D.tree)] (ext : ∀ t ∈ ts, External.MixedOrders H R ns all t)
include ext

theorem cost (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    (R.machine Z).solve s order ts = familyCost (Embeds H) := by
  rw [Machine.solve_eq]
  exact Program.all_embeddings ns all input (z.layout input)
    (External.MixedOrders.orders ext) s ok nd full

theorem passes (root : N) (ds : List (Direction D.tree))
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ (s : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ s.size = (up ++ down).length ∧
      s.size + 2 ≤ 2*ns.length ∧
      (R.machine Z).solve s (up ++ down) ts = familyCost (Embeds H) := by
  obtain ⟨s,u,v,p,h,g,len,le,eq⟩ := Program.two_passes ns all input (z.layout input)
    (External.MixedOrders.orders ext) root ds nd full
  exact ⟨s,u,v,p,h,g,len,le,((R.machine Z).solve_eq ..).trans eq⟩

end Setup
end ConvexOrthogonal.SPQR.Rotations
