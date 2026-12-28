import ConvexOrthogonal.GeneralBiconnected.ContextExtract

/-! §4.1 le:21(b). Re-serialization of the ambient plane.
The starting position on the external face may change. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E : Type} {G H B : Plane E} {s : Shape E}

structure Recut (G B : Plane E) : Prop where
  part : B.Partitions
  outer : G.outer.IsRotated B.outer
  vertices : SameRows G.vertices B.vertices
  walks : SameRows (G.outer :: G.inner) (B.outer :: B.inner)

namespace Recut
variable (h : Recut G B)
include h

theorem embeds (g : H.Embeds G) : H.Embeds B := by
  have edges := h.vertices.edges g.part h.part
  refine ⟨?_,edges.symm.trans g.edges,h.part,?_,?_,?_,?_,?_⟩
  · intro l m
    obtain ⟨t,mt,e⟩ := h.vertices.toLeft l m
    obtain ⟨v,mv,p⟩ := g.same t mt
    exact ⟨v,mv,e.perm.symm.trans p⟩
  · intro w hw x y step
    obtain ⟨v,hv,eq⟩ := h.walks.toLeft w hw
    obtain ⟨a,b,rfl,rfl⟩ := Outer.split_rotation eq
    obtain ⟨t,m,k⟩ := g.rot _ hv x y step.rotate
    obtain ⟨z,hz,ez⟩ := h.vertices.toRight _ m
    obtain ⟨c,d,rfl,rfl⟩ := Outer.split_rotation ez
    exact ⟨_,hz,k.rotate⟩
  · have mem (x) (hx : x ∈ darts B.edges) : x ∈ darts G.edges :=
      (mem_darts _ _).mpr (edges.mem_iff.mpr ((mem_darts _ _).mp hx))
    intro x hx y hy
    have path := g.conn x (mem x hx) y (mem y hy)
    clear hx hy
    induction path with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
    | rel _ _ step =>
      apply Relation.EqvGen.rel
      rcases step with ⟨v,hv,a,b⟩ | ⟨he,k⟩
      · obtain ⟨w,hw,eq⟩ := h.vertices.toRight _ hv
        exact .inl ⟨_,hw,eq.mem_iff.mp a,eq.mem_iff.mp b⟩
      · exact .inr ⟨edges.mem_iff.mp he,k⟩
  · have a := h.walks.length
    rw [List.length_cons,List.length_cons] at a
    rw [← h.vertices.length,← edges.length_eq,← Nat.succ.inj a]
    exact g.euler
  · intro f mf v mv x hx y hy a b
    obtain ⟨t,mt,r⟩ := h.vertices.toLeft _ mv
    obtain ⟨l,ml,e⟩ := h.walks.toLeft f mf
    exact g.faces l ml t mt x (r.mem_iff.mpr hx) y (r.mem_iff.mpr hy)
      (e.mem_iff.mpr a) (e.mem_iff.mpr b)
  · intro f mf
    obtain ⟨l,ml,e⟩ := h.walks.toLeft f mf
    exact (g.faceSize l ml).trans_eq e.perm.length_eq

omit h in
private theorem face {a b : List (Dart E)} {k : PathType}
    (e : a.IsRotated b) (ok : k.faceWord (s.boundary a) true) :
    k.faceWord (s.boundary b) true := by
  obtain ⟨a,b,rfl,rfl⟩ := Outer.split_rotation e
  rw [Shape.boundary_append,PathType.faceWord,rot_append] at ok
  rw [Shape.boundary_append,PathType.faceWord,rot_append,Int.add_comm,cyclicNoPair_rotate]
  exact ok

theorem convex (ne : G.outer ≠ []) (hs : G.Convex s) : B.Convex s := by
  obtain ⟨sec,out,inner⟩ := (convex_faces G s true).mp hs
  refine (convex_faces B s true).mpr ⟨?_,face h.outer out,?_⟩
  · intro v mv
    obtain ⟨t,mt,e⟩ := h.vertices.toLeft _ mv
    unfold SectorSum
    rw [← (e.perm.map _).sum_eq]
    exact sec t mt
  intro f mf
  obtain ⟨l,ml,e⟩ := h.walks.toLeft f (List.mem_cons_of_mem _ mf)
  rcases List.mem_cons.mp ml with rfl | m
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    have nd := h.part.walks.symm.nodup (darts_nodup _ h.part.unique)
    rw [List.flatten_cons,List.nodup_append] at nd
    exact (nd.2.2 x (h.outer.mem_iff.mp hx) x
      (List.mem_flatten.mpr ⟨_,mf,e.mem_iff.mp hx⟩) rfl).elim
  exact face e (inner l m)

end Recut
end ConvexOrthogonal.Oracle.Seam
