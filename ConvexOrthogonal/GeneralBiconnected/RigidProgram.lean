import ConvexOrthogonal.GeneralBiconnected.RigidFamily
import ConvexOrthogonal.GeneralBiconnected.MixedStatic

/-! §5.6. A program whose rigid steps use explicit lists of skeleton
rotations. Surface, including all frame realizations, is an invariant
proved by induction on the directed expansion. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Plane Plane.Removal Table Direction
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {ts : List (Trial D)} [DecidableEq E]

def Op.Expanded (a : Op L d u v) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (P : Region E) (B : Frame E → Prop) : Prop :=
  match a with
  | .basic g => g.Wired ∧ P = g.region F ∧ B = g.frames A
  | .rigid _ R =>
    (∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y) ∧
    ∃ (J : Type) (dec : DecidableEq J) (S : RFamily D d J),
      let _ := dec
      S.Wired H L u v ∧ P = S.region F ∧ B = S.frames A ∧ ∀ q h, (R q h).Static J F P

theorem Op.Expanded.step {a : Op L d u v} {P : Region E} {B : Frame E → Prop}
    (h : a.Expanded H F A P B) (hp : H.Partitions)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    a.Static H F A P B ∧ Surface H D d u v P B := by
  cases a with
  | basic g =>
    obtain ⟨wired,rfl,rfl⟩ := h
    exact ⟨⟨wired,rfl,rfl⟩,g.surface wired hp poles uv ih⟩
  | rigid _ R =>
    obtain ⟨ports,J,dec,S,wire,rfl,rfl,cover⟩ := h
    have plane := wire.surface ih
    exact ⟨⟨plane,ports,fun q h => ⟨J,dec,cover q h⟩⟩,plane⟩

namespace Program
variable {I : Program D L}

structure Expanded (I : Program D L) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (I i).Expanded H F A (F i) (A i)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Expanded

variable (h : I.Expanded H F A ts) (input : Input H)
include h input

theorem invariant (ns : List N) (all : ∀ n, n ∈ ns) (i : Wire D) :
    (I i).Static H F A (F i) (A i) ∧ Situated H L F A i := by
  apply (h.localData i).step input.part h.poles (h.poles i)
  intro j hj
  exact (invariant ns all j).2
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem static (ns : List N) (all : ∀ n, n ∈ ns) : I.Static H F A ts :=
  ⟨h.poles,fun i => (h.invariant input ns all i).1,h.darts,h.root⟩

theorem layout (ns : List N) (all : ∀ n, n ∈ ns) : I.Layout H F A ts :=
  (h.static input ns all).layout

variable [DecidableEq (Direction D.tree)]

theorem optimum (ns : List N) (all : ∀ n, n ∈ ns)
    (orders : Orders H A ts) (slots : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = familyCost (Embeds H) :=
  (h.static input ns all).optimum ns all input orders slots ok nd full

end Expanded
end Program
end ConvexOrthogonal.SPQR.Mixed
