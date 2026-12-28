import ConvexOrthogonal.GeneralBiconnected.ROpenSymbolic
import ConvexOrthogonal.GeneralBiconnected.RigidCanonical

/-! §5.3 le:compatible-R-oracle. Construct the family of kits
simultaneously for all messages. The choice of an opening only
uses the incidence certificates. The additional external ordering
property is the one for marked child embeddings. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Oracle Rotations
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {ds : List (Direction D.tree)} {B : Skeletons D ds} {d : Direction D.tree}
    {ns : List N} {all : ∀ i, i ∈ ns} {c : Cuts D H} {X : Rotations B.Children D c.ports}
    {marks : Direction D.tree → E → Bool} {inc : ∀ i, (X i).Incidences H (B.graph i.1.src)}
    (rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (orders : Pertinent inc ns all marks)

namespace Skeletons.Opened
variable {b : Bool} (o : B.Opened d b)

theorem named (label : Labelled D (B.graph d.src)) (t : PairType) (a : Bool) :
    (o.symbolic label degree edges orders t a).Named :=
  c.named_offers o.star ⟨label.rows⟩ degree edges (o.mirrors fun _ => false)
    (situated c.input c.all_named inc ns all) (orders.at_opening o.star) t a

include rigid degree edges orders in
theorem generate (tag : Bool) :
    let p : LocalOrder (B.Children d.src) c.ports d (c.spec d tag) (c.spec d (!tag)) :=
      .rigid (o.mirrors (fun _ => false))
    ∃ a : p.Kits, p.Materials a H marks X ns all := by
  obtain ⟨r⟩ := rigid _ o.star.rigid
  let g := labelled r.rows r.name r.ends
  have n := o.named degree edges orders g
  exact ⟨_, Mirrors.symbolic_materials (o.symbolic g degree edges orders) o.long n marks⟩

end Skeletons.Opened

namespace Rotations
include rigid degree edges orders

theorem at_origin (i : Wire D)
    {p : LocalOrder (B.Children i.1.src) c.ports i.1 (c.ports i).1 (c.ports i).2}
    (origin : LocalOrder.Origin (L:=c.ports) B i p) :
    ∃ a : p.Kits, p.Materials a H marks X ns all := by
  cases p with
  | basic _ => exact ⟨ULift.up (),True.intro⟩
  | rigid _ =>
    obtain ⟨r,o,rfl,_⟩ := origin
    exact o.generate rigid degree edges orders i.2

theorem generate (origin : ∀ i, LocalOrder.Origin (L:=c.ports) B i (X i)) :
    ∃ a : X.Kits, ∀ i, (X i).Materials (a i) H marks X ns all := by
  choose a ok using fun i => at_origin rigid degree edges orders i (origin i)
  exact ⟨a,ok⟩

end Rotations
end ConvexOrthogonal.SPQR
