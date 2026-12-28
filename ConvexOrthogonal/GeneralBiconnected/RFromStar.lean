import ConvexOrthogonal.GeneralBiconnected.RRead
import ConvexOrthogonal.GeneralBiconnected.MirrorOrders

/-! §2 le:spqr. Converting the cyclic orders of a labelled skeleton
to both choices at R. The bijection on children is a consequence of
the labels of the star and of deleting the reference edge. -/
namespace ConvexOrthogonal.SPQR
open Plane Lens.Mirror
variable {N E V J : Type} {D : Data N E V} {G : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)}

structure RStar (D : Data N E V) {G : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)} (r : G.Removal x) : Prop where
  rigid : D.kind x.1.src = .R
  labels : ∀ i, i ∈ G.edges ↔ i.src = x.1.src
  surface : G.CutSurface
  degree : ∀ v ∈ G.vertices, 3 ≤ v.length
  outside : r.graph.SimpleFace r.graph.outer

namespace RStar
variable {r : G.Removal x} (z : RStar D r) (n : RNames r.edges J) (bits : J → Bool)

theorem cut (z : RStar D r) : r.graph.CutSurface :=
  r.cut_surface z.surface z.degree z.outside

theorem child (z : RStar D r) (c : Direction D.tree) : c ∈ r.edges ↔ x.1.Child c.flip := by
  constructor
  · intro hc
    have hs := (z.labels c).mp (r.es.mem_iff.mpr (List.mem_cons_of_mem _ hc))
    have ne := (List.nodup_cons.mp (r.es.nodup z.surface.part.unique)).1
    refine ⟨hs,fun eq => ne ?_⟩
    have e : c = x.1 := by
      change c.dst = x.1.dst at eq
      have same (a b : Direction D.tree) (h : a.src = b.src) (g : a.dst = b.dst) :
          a = b := by cases a; cases b; congr
      exact same _ _ hs eq
    exact e ▸ hc
  · intro hc
    have hm := r.es.mem_iff.mp ((z.labels c).mpr hc.1)
    exact (List.mem_cons.mp hm).resolve_left (fun e => hc.2 (congrArg Direction.dst e))

def step (z : RStar D r) (n : RNames r.edges J) (bits : J → Bool)
    (o : ROrder J) (p : o.Planar) : RStep D x.1 J where
  rigid := z.rigid
  order := o
  planar := p
  wire j := ((n.edge j).flip,bits j)
  child j := (z.child _).mp (n.home j)
  distinct i j e := (n.right i).symm.trans
    ((congrArg n.key (congrArg Direction.flip e)).trans (n.right j))
  all c hc := by
    have m := (z.child c.flip).mpr hc
    exact ⟨n.key c.flip,congrArg Direction.flip (n.left _ m)⟩

def mirrors (z : RStar D r) (n : RNames r.edges J) (bits : J → Bool) : Mirrors D x.1 J where
  front := z.step n bits _ (r.front.planar z.cut n)
  back := z.step n bits _ ((r.back z.surface.part z.surface.order).planar z.cut.mirror n)
  labels := rfl
  first := by
    change ((side r.L).start :: (r.R.start :: r.ur).reverse.tail).map n.code =
      ((r.R.start :: r.ur).map n.code).reverse
    rw [← r.at_first z.surface.part z.surface.order,List.map_reverse]
  second := by
    change ((side r.R).start :: (r.L.start :: r.vr).reverse.tail).map n.code =
      ((r.L.start :: r.vr).map n.code).reverse
    rw [← r.at_second z.surface.part z.surface.order,List.map_reverse]
  rest := by
    intro l hl
    change l ∈ r.vertices.map (List.map n.code) at hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    refine ⟨(v.map n.code).reverse,?_,.refl _⟩
    exact List.mem_map.mpr ⟨v.reverse,List.mem_map_of_mem hv,List.map_reverse⟩
  other := by
    intro l hl
    change l ∈ (r.vertices.map List.reverse).map (List.map n.code) at hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    refine ⟨u.map n.code,List.mem_map_of_mem hu,?_⟩
    rw [List.map_reverse]

theorem front_edge (z : RStar D r) (y : Dart (Direction D.tree)) (hy : y.1 ∈ r.edges) :
    ((z.mirrors n bits).front.wire (n.code y).1).1.flip = y.1 := n.left _ hy

theorem back_edge (z : RStar D r) (y : Dart (Direction D.tree)) (hy : y.1 ∈ r.edges) :
    ((z.mirrors n bits).back.wire (n.code y).1).1.flip = y.1 := n.left _ hy

end RStar
end ConvexOrthogonal.SPQR
