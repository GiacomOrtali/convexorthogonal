import ConvexOrthogonal.GeneralBiconnected.BoundaryTrial

/-! §§2,4.1 le:boundary-faces. Every edge direction occurs below
some real root on its opposite side. There is no requirement on
the geometric location of that real edge in the given embedding. -/
namespace ConvexOrthogonal.SPQR
open Plane Direction
variable {N E V : Type} {D : Data N E V} {H G : Plane E}
    {ts : List (Trial D)} {ns : List N}

theorem Cuts.above (c : Cuts D H) (all : ∀ i, i ∈ ns)
    (roots : ts.map Trial.dart = darts H.edges) (d : Direction D.tree) :
    ∃ t ∈ ts, Relation.ReflTransGen Direction.Child t.wire.1 d := by
  by_cases q : D.kind d.dst = .Q
  · let e := D.real d.dst q
    have mem : (e,false) ∈ ts.map Trial.dart := by
      rw [roots,mem_darts]; exact c.input.allEdges e
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp mem
    have dst := t.destination
    rw [eq] at dst
    change t.wire.1.dst = D.q e at dst
    have here : D.q e = d.dst := D.inverse _ _
    have src : t.wire.1.src = d.src := D.leaf e _ _
      (by rw [← dst]; exact D.tree.symm t.wire.1.edge)
      (by rw [here]; exact D.tree.symm d.edge)
    have ext {a b : Direction D.tree} (x : a.src = b.src) (y : a.dst = b.dst) : a = b := by
      cases a; cases b; congr
    exact ⟨t,mt,by rw [ext src (dst.trans here)]⟩
  obtain ⟨_,e,he,_⟩ := ((c.common d _).mpr (.inl rfl)).2
  obtain ⟨j,hj,_⟩ := (split_side (D:=D) (d:=d.flip) q e).mp he
  obtain ⟨t,m,path⟩ := c.above all roots j.flip
  exact ⟨t,m,.tail path ⟨hj.1.symm,Ne.symm hj.2⟩⟩
termination_by weight ns d.flip
decreasing_by exact hj.smaller ns (all _)

theorem Cuts.augmented (c : Cuts D H) (d : Direction D.tree)
    (g : Boundary.NoCut D.endpoints (fun _ => True)) :
    Boundary.NoCut (Boundary.withRef D.endpoints (D.poles d.src d.dst))
      (D.augmented d.src d.dst) :=
  D.augmented_no_cut d.edge g (c.distinct d)
    ((c.common d _).mpr (.inl rfl)).1 ((c.common d _).mpr (.inr rfl)).1
    (fun x a b => (c.common d x).mp ⟨a,b⟩)

namespace Rotations
variable {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))
    (roots : ts.map Trial.dart = darts H.edges) (poles : ∀ t ∈ ts, (t.root c.ports).At H)
    (orders : ∀ t ∈ ts, External.MixedOrders H R ns all t)
include inc roots poles orders

theorem carry_any (hg : Embeds H G) (d : Direction D.tree) :
    ∃ w : Wire D, w.1 = d ∧ G.Carries (R.regions ns all w) := by
  obtain ⟨t,m,path⟩ := c.above all roots d
  have root := Trial.carries c.input (situated c.input c.all_named inc ns all t.wire)
    (poles t m) (External.MixedOrders.orders orders t m) hg
  exact carry_path root path

def SeparatedIn (G : Plane E) (l r : Side E) :=
  ∃ x ∈ G.outer :: G.inner, ∃ y ∈ G.outer :: G.inner, x ≠ y ∧
    CyclicFactor l.darts x ∧ CyclicFactor r.darts y

theorem le_boundary_faces (hg : Embeds H G) (d : Direction D.tree) :
    ∃ (w : Wire D) (B : Plane E) (l r : Side E), w.1 = d ∧
      (∀ e, e ∈ B.edges ↔ SideOf D d e) ∧ R.regions ns all w B l r ∧
      Region.pertinent (underlying inc ns all w) B l r ∧ G.Carried B l r ∧ SeparatedIn G l r := by
  obtain ⟨w,rfl,B,l,r,m,⟨x,mx,hx⟩,⟨y,my,hy⟩,inner⟩ := carry_any inc roots poles orders hg d
  let data := situated c.input c.all_named inc ns all w
  obtain ⟨_,own,tracks⟩ := data.side.edges
  obtain ⟨edges,rot⟩ := tracks _ _ _ m
  obtain ⟨_,_,p⟩ := Classical.choose_spec (specimen_exists data)
  refine ⟨w,B,l,r,rfl,fun e => edges.mem_iff.trans (own.2 e),m,
    ⟨data.fixed c.input p m,rot,data.connected _ _ _ m,data.regular _ _ _ m⟩,
    ⟨⟨x,mx,hx⟩,⟨y,my,hy⟩,inner⟩,x,mx,y,my,?_,hx,hy⟩
  apply distinct_at_pole c.input.part hg (c.all_named w).1 (data.parts _ _ _ m)
    rot (data.outer _ _ _ m) (data.marked _ _ _ m).1 _ mx my hx.subset hy.subset
  intro f mf
  obtain ⟨t,mt,sub⟩ := inner _ mf
  exact ⟨t,mt,sub.perm.subset⟩

theorem le_boundary_interval (hg : Embeds H G) (d : Direction D.tree)
    (s : D.kind d.src = .S) (I : Direction D.tree → Prop)
    (ne : ∃ t, I t) (sub : ∀ t, I t → d.Child t) :
    ∃ (w : Wire D) (B : Plane E) (l r : Side E),
      (∀ e, e ∈ B.edges ↔ ∃ z, I z ∧ SideOf D z e) ∧ R.regions ns all w B l r ∧
      Region.pertinent (underlying inc ns all w) B l r ∧ G.Carried B l r ∧ SeparatedIn G l r := by
  obtain ⟨j,_,eq⟩ := (R (d,false)).interval s I ne sub
  obtain ⟨w,B,l,r,_,edges,h,m,a⟩ := le_boundary_faces inc roots poles orders hg j
  exact ⟨w,B,l,r,fun e => (edges e).trans (eq e),h,m,a⟩

end Rotations
end ConvexOrthogonal.SPQR
