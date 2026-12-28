import ConvexOrthogonal.GeneralBiconnected.ROpenOrders
import ConvexOrthogonal.GeneralBiconnected.RigidSymbolic

/-! §5.3. On symbolic names every query has an explicit vertex
list. In particular a missing answer cannot be caused by an
unsuccessful search for a suitable placement. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Oracle
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {L : Ports D} {K : N → Type}
    {u v : PoleSpec (Dart E)} {R : Rotations K D L} {ns : List N} {all : ∀ i, i ∈ ns}
    [DecidableEq J] [DecidableEq E]

namespace Mirrors
variable {m : Mirrors D d J} (M : m.Offers R ns all (Position J))
    (lengths : m.Long) (names : ∀ t b, (M t b).Named)

noncomputable def symbolic (u v : PoleSpec (Dart E)) : Plans M u v :=
  fun q _ b C => some ⟨_,(M q.kind b).installed q C (names _ b) (lengths b)⟩

noncomputable def symbolicKits (u v : PoleSpec (Dart E)) :
    (LocalOrder.rigid m : LocalOrder J L d u v).Kits :=
  fromSlots M (symbolic M lengths names u v)

omit [DecidableEq E] in
theorem symbolic_total (q : State u v) (h : q.ThreeCapState) (b : Bool) (C : Finset J) :
    symbolicKits M lengths names u v q h b C =
      some (((M q.kind b).installed q C (names _ b) (lengths b)).allocate.kit h) := rfl

theorem symbolic_materials (marks : Direction D.tree → E → Bool) :
    (LocalOrder.rigid m : LocalOrder J L d u v).Materials
      (symbolicKits M lengths names u v) H marks R ns all := by
  apply materials_of_slots
  intro q h b _ C _
  exact Option.some_ne_none _

end Mirrors

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    {B : Skeletons D ds} {c : Cuts D H} {X : Rotations B.Children D c.ports}
    {marks : Direction D.tree → E → Bool} {inc : ∀ i, (X i).Incidences H (B.graph i.1.src)}

namespace Skeletons.Opened
open Rotations
variable {b : Bool} (o : B.Opened d b)
    (label : Labelled D (B.graph d.src)) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (orders : Pertinent inc ns all marks)

noncomputable def symbolic :=
  o.batches label degree edges orders
    (fun _ => Position.join) (fun _ => Position.chain) (fun _ => Position.lens)

omit [DecidableEq E] in
theorem long : (o.mirrors (fun _ => false)).Long :=
  o.star.rows_length o.names _

end Skeletons.Opened
end ConvexOrthogonal.SPQR
