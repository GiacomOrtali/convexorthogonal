import ConvexOrthogonal.GeneralBiconnected.ROpenGenerate
import ConvexOrthogonal.GeneralBiconnected.DirectMenu
import ConvexOrthogonal.GeneralBiconnected.DirectQuerySymbolic

/-! §5.4. Generate the very same kits used at closure, retaining the
linear incidence bounds for every query, including rejected choices. -/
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

include rigid degree edges orders in
theorem directKits (tag : Bool) :
    let p : LocalOrder (B.Children d.src) c.ports d (c.spec d tag) (c.spec d (!tag)) :=
      .rigid (o.mirrors (fun _ => false))
    ∃ a : p.Kits, p.Materials a H marks X ns all ∧ p.Compact a (B.size d.src) := by
  obtain ⟨r⟩ := rigid _ o.star.rigid
  let g := labelled r.rows r.name r.ends
  have n := o.named degree edges orders g
  let M := o.symbolic g degree edges orders
  refine ⟨_,Mirrors.symbolic_materials M o.long n marks,?_⟩
  intro q h b C K made
  rw [Mirrors.symbolic_total] at made
  cases made
  exact (M q.kind b).symbolicCompact q C ((o.mirrors (fun _ => false) |>.chosen b).span
    (W:=B.graph d.src) o.star.labels)

end Skeletons.Opened

namespace Rotations
include rigid degree edges orders

theorem direct_origin (i : Wire D)
    {p : LocalOrder (B.Children i.1.src) c.ports i.1 (c.ports i).1 (c.ports i).2}
    (origin : LocalOrder.Origin (L:=c.ports) B i p) :
    ∃ a : p.Kits, p.Materials a H marks X ns all ∧ p.Compact a (B.size i.1.src) := by
  cases p with
  | basic _ => exact ⟨ULift.up (),True.intro,True.intro⟩
  | rigid _ =>
    obtain ⟨r,o,rfl,_⟩ := origin
    exact o.directKits rigid degree edges orders i.2

theorem direct_generate (origin : ∀ i, LocalOrder.Origin (L:=c.ports) B i (X i)) :
    ∃ a : X.Kits, (∀ i, (X i).Materials (a i) H marks X ns all) ∧
      ∀ i, (X i).Compact (a i) (B.size i.1.src) := by
  choose a ok size using fun i => direct_origin rigid degree edges orders i (origin i)
  exact ⟨a,ok,size⟩

end Rotations
end ConvexOrthogonal.SPQR
