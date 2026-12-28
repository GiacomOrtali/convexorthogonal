import ConvexOrthogonal.GeneralBiconnected.BoundaryFilter
import ConvexOrthogonal.SeriesParallel.BoundaryDigon

/-! §§2,4.1 le:boundary-faces. All three conclusions for any
direction, and for every proper interval at a refined S node.
The two faces live in the given whole embedding. The induced
cyclic orders are compared by filtering its actual vertex lists. -/
namespace ConvexOrthogonal
open Plane Plane.Outer
variable {E : Type} {G H : Plane E}

theorem Plane.Induced.exact [DecidableEq E] (h : G.Induced H)
    (gp : G.Partitions) (hp : H.Partitions) (ne : ∀ l ∈ H.vertices, l ≠ [])
    (t : List (Dart E)) (mt : t ∈ G.vertices) :
    t.filter (fun x => decide (x.1 ∈ H.edges)) ≠ [] ↔
      ∃ a ∈ H.vertices, a.IsRotated (t.filter (fun x => decide (x.1 ∈ H.edges))) := by
  constructor
  · intro nonempty
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨i,e⟩ := List.mem_filter.mp m
    obtain ⟨a,ma,mx⟩ := List.mem_flatten.mp (hp.vertices.mem_iff.mpr
      ((mem_darts x _).mpr (of_decide_eq_true e)))
    obtain ⟨b,mb,r⟩ := h a ma
    have eq := Lens.Boundary.unique gp mt mb i (List.mem_filter.mp (r.mem_iff.mp mx)).1
    exact ⟨a,ma,eq.symm ▸ r⟩
  rintro ⟨a,ma,e⟩ h
  have := e.perm.length_eq
  exact ne _ ma (List.length_eq_zero_iff.mp (by rw [this,h]; rfl))

namespace SPQR
variable {N V : Type} {D : Data N E V} {ts : List (Trial D)} {ns : List N}

def SimpleAugmentation (D : Data N E V) (d : Direction D.tree) : Prop :=
  ∀ (U : Type) [Fintype U], External.BiconnectedBoundaries U (Option E) →
    ∀ B : Incidence U (Option E), Boundary.Names B
      (Boundary.withRef D.endpoints (D.poles d.src d.dst)) (D.augmented d.src d.dst) →
      ∀ P : Plane (Option E), B.Rows P → ∀ f ∈ P.outer :: P.inner,
        2 ≤ f.length ∧ P.SimpleFace f

theorem Cuts.simple_augmented (c : Cuts D H) (d : Direction D.tree)
    (g : Boundary.NoCut D.endpoints (fun _ => True)) : SimpleAugmentation D d := by
  intro U inst ext B named P rows
  exact named.simple rows ext (c.augmented d g)

namespace Rotations
variable [DecidableEq E] {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))
    (roots : ts.map Trial.dart = darts H.edges) (poles : ∀ t ∈ ts, (t.root c.ports).At H)
    (orders : ∀ t ∈ ts, External.MixedOrders H R ns all t)
    (g : Boundary.NoCut D.endpoints (fun _ => True))

def Observation (D : Data N E V) (H : Plane E) (d : Direction D.tree) :=
  Boundary.NoCut (Boundary.withRef D.endpoints (D.poles d.src d.dst))
    (D.augmented d.src d.dst) ∧ SimpleAugmentation D d ∧
  ∀ G, Embeds H G → ∃ (B : Plane E) (l r : Side E),
    (∀ e, e ∈ B.edges ↔ SideOf D d e) ∧ B.Partitions ∧ B.FollowsRotation ∧
    B.DartConnected ∧ B.RegularBoundary l r ∧ B.outer = r.darts ++ l.darts ∧
    G.Induced B ∧ G.Carried B l r ∧ SeparatedIn G l r

include inc roots poles orders g

theorem observation (d : Direction D.tree) : Observation D H d := by
  refine ⟨c.augmented d g,c.simple_augmented d g,?_⟩
  intro G hg
  obtain ⟨w,B,l,r,_,edges,m,p,paths,k⟩ := le_boundary_faces inc roots poles orders hg d
  let s := situated c.input c.all_named inc ns all w
  exact ⟨B,l,r,edges,s.parts _ _ _ m,p.2.1,p.2.2.1,p.2.2.2,s.outer _ _ _ m,
    s.induced hg m paths,paths,k⟩

theorem interval_observation (d : Direction D.tree) (s : D.kind d.src = .S)
    (I : Direction D.tree → Prop) (ne : ∃ t, I t) (sub : ∀ t, I t → d.Child t) :
    ∃ j : Direction D.tree, (∀ e, SideOf D j e ↔ ∃ z, I z ∧ SideOf D z e) ∧
      Observation D H j := by
  obtain ⟨j,_,e⟩ := (R (d,false)).interval s I ne sub
  exact ⟨j,e,observation inc roots poles orders g j⟩

end Rotations
end SPQR
end ConvexOrthogonal
