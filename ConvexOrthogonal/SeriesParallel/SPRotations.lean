import ConvexOrthogonal.External.SPQR
import ConvexOrthogonal.SeriesParallel.FrameBuild
import ConvexOrthogonal.SeriesParallel.RemovalSame
import ConvexOrthogonal.SeriesParallel.SPCorrect

/-! §4.5 le:22, th:28. Derive coverage of the marked cuts from the
vertex rotation theorem. In particular it is unnecessary to hypothesize
that the restriction of any assignment admits a state. -/
namespace ConvexOrthogonal
open Plane Plane.Removal Table
variable {E : Type} {H G : Plane E} {d : Dart E} {u v : PoleSpec (Dart E)}

theorem Plan.remove {t : Plan E u v} (w : t.Wired) (nd : (d.1 :: t.edges).Nodup)
    (orders : External.SPOrders H d t) (hg : Embeds H G) (r : Removal G d) :
    ∃ K, SameCut r.graph K ∧ t.region K r.L r.R := by
  obtain ⟨f,choice,rot⟩ := orders G hg
  obtain ⟨_,K,l,m,pk,z⟩ := t.builds w (List.nodup_cons.mp nd).2 f choice
  let c := z.branch
  have cmp : SameRows G.vertices (c.insertEdge d).vertices := by
    rw [show (c.insertEdge d).vertices = f.close d from z.close_eq d]
    exact rot
  obtain ⟨part,hf,_,eul,_⟩ := valid_of_cut (c.undo d) (c.same d).symm pk nd
  have gn : ∀ a ∈ G.inner, a ≠ [] := by
    intro a ha
    have := hg.faceSize a (List.mem_cons_of_mem _ ha)
    rintro rfl
    contradiction
  have kn : ∀ a ∈ (c.insertEdge d).inner, a ≠ [] := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp
    · exact z.nonempty a ha
  obtain ⟨eq,hl,hr⟩ := r.same_cut (c.undo d) hg.part part hg.rot hf hg.euler eul cmp gn kn
  refine ⟨K,eq.trans (c.same d).symm,?_⟩
  rw [hl,hr]
  exact pk

namespace SPQR.Instructions
open Direction
variable {N V : Type} {D : Data N E V} {L : Ports D}
  {I : Instructions D L} {ns : List N} {all : ∀ n, n ∈ ns}
  {ts : List (Trial D)} {order : List (Direction D.tree)}

structure Layout (I : Instructions D L) (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  wired : ∀ i, (I i).Wired
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

def Orders (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns) (H : Plane E)
    (ts : List (Trial D)) : Prop :=
  ∀ t ∈ ts, External.SPOrders H t.dart (I.expand ns all t.wire)

theorem complete (h : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts) :
    I.Complete ns all H ts where
  poles := lay.poles
  darts := lay.darts
  root := lay.root
  remove t ht _G hg r := Plan.remove (I.wired ns all lay.wired t.wire)
    ((I.real_edge_perm ns all h t).symm.nodup h.part.unique) (ext t ht) hg r

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

theorem th_28_cost (h : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) (three : Bool) :
    I.solve three order ts = familyCost (Embeds H) :=
  I.solve_correct ns all h.family ((complete h lay ext).coverage h) ok nd full three

/-- Two passes suffice. Both exact and dominance scans give the
same optimum, including the case of infeasibility. -/
theorem th_28_passes (h : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (root : N) (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ up down, (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ (up ++ down).length + 2 ≤ 2*ns.length ∧
      ∀ three, I.solve three (up ++ down) ts = familyCost (Embeds H) := by
  obtain ⟨up,down,perm,a,b,hp⟩ := Direction.two_passes root ns all ds
  exact ⟨up,down,perm,a,b,perm.length_eq ▸ Direction.number_of_writes root ns all ds nd,
    th_28_cost h lay ext hp (perm.symm.nodup nd) (fun i => perm.mem_iff.mpr (full i))⟩
end SPQR.Instructions
end ConvexOrthogonal
