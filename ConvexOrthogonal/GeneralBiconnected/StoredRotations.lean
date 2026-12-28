import ConvexOrthogonal.GeneralBiconnected.StoredPreprocess
import ConvexOrthogonal.GeneralBiconnected.RotationSolution

/-! §5.6 th:general-variable-embedding. Link the executable reference
backtracking to the two actual mirror scans and their shared cost. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Plane.Removal Table Direction Instructions
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
  {H : Plane E} {A : Wire D → Frame E → Prop} [DecidableEq E] [DecidableEq J]

theorem Mixed.Scan.Grounded.diagrams {M : Scan J L d q} (h : M.Grounded F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    Nonempty (M.schemes.batch.catalog.Diagrams F (M.family.region F)) := by
  have sound (i) (hi : i ∈ M.schemes.batch.list) :
      (M.schemes.batch.pattern i).Wired M.family F := by
    obtain ⟨b,C,hc,e⟩ := (M.schemes.present _).mp ⟨i,hi,rfl⟩
    obtain ⟨K,eq,hp⟩ := Option.map_eq_some_iff.mp e
    rw [← hp]
    exact (h.valid b C hc K eq).wired (M.mem b)
  constructor
  rintro ⟨i,s⟩ m
  obtain ⟨hi,hk⟩ := (M.schemes.batch.mem i s).mp m
  exact fun fees e => Classical.choice
    ((sound _ hi s hk).2.diagram (sound _ hi s hk).1 input ih fees e)

def Mixed.Generator.decisions (a : Mixed.Generator J L d u v) : a.expand.Equalities := by
  cases a with
  | basic => exact ()
  | rigid k R => exact fun q h j => ((R q h).batch.pattern j.1).equality

theorem LocalOrder.geometry (p : LocalOrder J L d u v) (z : p.Builder)
    {sub : Wire D → View E}
    (valid : p.Checked z H (fun j => (sub j).region)) (input : H.Input)
    (ih : ∀ j : Wire D, d.Child j.1 →
      Situated H L (fun i => (sub i).region) (fun i => (sub i).frames) j) :
    Nonempty ((p.compile z).expand.Geometry (fun i => (sub i).region) (p.view sub).region) := by
  cases p with
  | basic => exact ⟨PUnit.unit⟩
  | rigid m =>
    change Templates.Checked z m H (fun j => (sub j).region) at valid
    exact ⟨fun q h => Classical.choice ((valid.placed q h).diagrams input ih)⟩

namespace Rotations.Setup
variable {K : N → Type} [∀ i, DecidableEq (K i)] {R : Rotations K D L}
    {ns : List N} {all : ∀ n, n ∈ ns} {Z : R.Builders} {ts : List (Trial D)}
    (z : R.Setup ns all Z H ts) (input : Input H)
include z input

theorem diagrams :
    Nonempty (∀ i, ((R.machine Z).program i).Geometry (R.regions ns all) (R.regions ns all i)) := by
  constructor
  intro i
  have a := (R i).geometry (Z i) (sub:=R.views ns all) (z.localData i) input
    (fun j _ => (z.invariant input j).2)
  rw [← R.equation ns all i] at a
  exact Classical.choice a

variable [DecidableEq (Direction D.tree)] (ext : ∀ t ∈ ts, External.MixedOrders H R ns all t)
    (s : Slots D.tree) (order : List (Direction D.tree))
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)

def optimalRef (geo : ∀ i, ((R.machine Z).program i).Geometry (R.regions ns all) (R.regions ns all i)) :
    Outcome H :=
  (R.machine Z).program.optimizeRef (fun i => ((R.machine Z) i).decisions) geo ns all s order
    ok nd full ts input (z.layout input) (External.MixedOrders.orders ext)

include ext ok nd full in
theorem value (geo : ∀ i, ((R.machine Z).program i).Geometry (R.regions ns all) (R.regions ns all i)) :
    (z.optimalRef input ext s order ok nd full geo).value = (R.machine Z).solve s order ts := by
  rw [z.cost input ext s ok nd full]
  generalize z.optimalRef input ext s order ok nd full geo = out
  cases out with
  | impossible h =>
    symm
    rw [familyCost,Outcome.value,minimum_none]
    exact fun ⟨_,G,p,v,hv,_⟩ => h ⟨G,p,v,hv⟩
  | optimal n x least =>
    symm
    rw [familyCost,Outcome.value,minimum_some]
    exact ⟨⟨x.graph,x.embeds,x.shape,x.convex,x.cost⟩,by
      rintro _ ⟨G,p,v,hv,rfl⟩
      exact least _ p _ hv⟩

end Rotations.Setup
end ConvexOrthogonal.SPQR
