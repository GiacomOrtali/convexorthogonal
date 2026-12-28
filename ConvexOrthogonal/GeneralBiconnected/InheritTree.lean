import ConvexOrthogonal.GeneralBiconnected.InheritOrders
import ConvexOrthogonal.GeneralBiconnected.MixedCuts
import ConvexOrthogonal.External.MixedOrders

/-! §5.1 le:three-cap-root. The existence of an actual restriction
at every descendant follows by induction from le:22. The bound also
holds for every sequence of such restrictions. -/
namespace ConvexOrthogonal.SPQR
open Plane Plane.Removal
variable {N E V : Type} {D : Data N E V} {H G : Plane E}

/-- Record a sequence of actual restrictions including the selected
view of the poles at every step. -/
inductive Descent (L : Ports D) (F : Wire D → Region E) (r : Wire D) (p : Item E) :
    Wire D → Item E → Prop
  | start : Descent L F r p r p
  | step {v w : Wire D} {x y : Item E} (prev : Descent L F r p v x)
      (child : v.1.Child w.1) (mem : (F w).items y)
      (state : ∃ t : State (L w).1 (L w).2, y.2.HasState t)
      (cut : Inherits x y) : Descent L F r p w y

theorem Descent.small {L : Ports D} {F : Wire D → Region E} {r w : Wire D} {p x : Item E}
    (path : Descent L F r p w x) (h : Oracle.Small p) :
    x.2.shape = p.2.shape ∧ Oracle.Small x := by
  induction path with
  | start => exact ⟨rfl,h⟩
  | step _ _ _ _ cut ih => exact ⟨cut.shape.trans ih.1,cut.small ih.2⟩

namespace Rotations
variable {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports} {ns : List N}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))

include inc in
theorem descendant {r : Wire D} {p : Item E}
    (parent : (R.regions ns all r).items p) {q : State (c.ports r).1 (c.ports r).2}
    (hs : p.2.HasState q) {j : Direction D.tree}
    (path : Relation.ReflTransGen Direction.Child r.1 j) :
    ∃ (w : Wire D) (x : Item E) (t : State (c.ports w).1 (c.ports w).2),
      w.1 = j ∧ (R.regions ns all w).items x ∧ x.2.HasState t ∧
        Descent c.ports (R.regions ns all) r p w x := by
  induction path with
  | refl => exact ⟨r,p,q,rfl,parent,hs,.start⟩
  | tail _ child ih =>
    obtain ⟨v,x,t,rfl,mem,hx,prev⟩ := ih
    obtain ⟨w,e,y,u,g,hy,cut⟩ := inherits inc mem hx child
    exact ⟨w,y,u,e,g,hy,.step prev (e.symm ▸ child) g ⟨u,hy⟩ cut⟩

variable [DecidableEq E] {ts : List (Trial D)}
    (roots : ts.map Trial.dart = darts H.edges) (poles : ∀ t ∈ ts, (t.root c.ports).At H)
    (orders : ∀ t ∈ ts, External.MixedOrders H R ns all t)
include inc roots poles orders

theorem le_three_cap_root (hg : Embeds H G) {s : Shape E} (hc : G.Convex s) :
    ∃ t ∈ ts, t.dart ∈ G.outer ∧ ∃ (r : Removal G t.dart) (B : Plane E)
      (same : SameCut r.graph B),
      let p : Item E := ⟨B,same.copy (r.restrict hg.part hc hg.euler)⟩
      (R.regions ns all t.wire).items p ∧ Oracle.Small p ∧
      (∀ j, Relation.ReflTransGen Direction.Child t.wire.1 j →
        ∃ (w : Wire D) (x : Item E), w.1 = j ∧
          (Region.pertinent (underlying inc ns all w)).items x ∧
          Descent c.ports (R.regions ns all) t.wire p w x ∧ x.2.shape = s ∧ Oracle.Small x) ∧
      ∀ w x, Descent c.ports (R.regions ns all) t.wire p w x → Oracle.Small x := by
  obtain ⟨d,m,r,cap⟩ := c.input.family.root hg hc
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (roots.symm ▸ m : d ∈ ts.map Trial.dart)
  have cut := Trial.cuts c.input (situated c.input c.all_named inc ns all t.wire)
    (poles t mt) (External.MixedOrders.orders orders t mt)
  obtain ⟨B,same,inB⟩ := cut.remove G hg r
  let p : Item E := ⟨B,same.copy (r.restrict hg.part hc hg.euler)⟩
  have loc : r.Located (c.ports t.wire).1 (c.ports t.wire).2 :=
    (poles t mt).located c.input.part hg.same r
  obtain ⟨q,hq⟩ := has_state loc (r.read_back hg.part hc hg.euler).1
  have mem : (R.regions ns all t.wire).items p := inB
  have small : Oracle.Small p := ⟨(fun h => nomatch h),fun _ => cap⟩
  refine ⟨t,mt,r.outerCut.mem,r,B,same,mem,small,?_,fun w x path => (path.small small).2⟩
  intro j path
  obtain ⟨w,x,_,e,mx,_,hx⟩ := descendant inc mem (same.state hq) path
  exact ⟨w,x,e,actual inc w mx,hx,hx.small small⟩

end Rotations
end ConvexOrthogonal.SPQR
