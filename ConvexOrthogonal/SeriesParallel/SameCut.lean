import ConvexOrthogonal.SeriesParallel.Region
import ConvexOrthogonal.PlaneGraphs.OuterCycles

/-! §4.5 le:27. Equality of marked rotation data up to ordering of the
lists, and cyclic shifts of individual vertex and internal face rows.
The two outer visits fix the starting dart of the outside walk. -/
namespace ConvexOrthogonal
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)}

structure SameRows {A : Type} (x y : List (List A)) : Prop where
  length : x.length = y.length
  toRight : ∀ l ∈ x, ∃ t ∈ y, l.IsRotated t
  toLeft : ∀ t ∈ y, ∃ l ∈ x, l.IsRotated t

structure SameCut (G H : Plane E) : Prop where
  source : G.Partitions
  target : H.Partitions
  edges : G.edges.Perm H.edges
  vertices : SameRows G.vertices H.vertices
  inner : SameRows G.inner H.inner
  outer : G.outer = H.outer

namespace SameRows
variable {A : Type} {x y : List (List A)}
theorem symm (h : SameRows x y) : SameRows y x where
  length := h.length.symm
  toRight t ht := by
    obtain ⟨l,hl,e⟩ := h.toLeft t ht
    exact ⟨l,hl,e.symm⟩
  toLeft l hl := by
    obtain ⟨t,ht,e⟩ := h.toRight l hl
    exact ⟨t,ht,e.symm⟩
end SameRows

namespace SameCut
open PartialShape

theorem symm (h : SameCut G H) : SameCut H G :=
  ⟨h.target,h.source,h.edges.symm,h.vertices.symm,h.inner.symm,h.outer.symm⟩

theorem cost (h : SameCut G H) (s : Shape E) : G.cost s = H.cost s :=
  (h.edges.map _).sum_eq

theorem order (h : SameCut G H) {d : Dart E} {xs : List (Dart E)}
    (k : PoleOrder G d xs) : PoleOrder H d xs := by
  obtain ⟨hd,a,b,hm,rfl⟩ := k
  obtain ⟨l,hl,e⟩ := h.vertices.toRight _ hm
  obtain ⟨c,f,eq,eq'⟩ := Plane.Outer.split_rotation (e.symm.trans List.isRotated_append)
  exact ⟨hd,c,f,eq ▸ hl,eq'.symm⟩

def copy (h : SameCut G H) (p : PartialShape G) : PartialShape H where
  shape := p.shape
  angle := p.angle
  left := p.left
  right := p.right
  kind := p.kind
  partition := h.target
  euler := by rw [← h.vertices.length,← h.inner.length,← h.edges.length_eq]; exact p.euler
  sectors l hl := by
    obtain ⟨t,ht,e⟩ := h.vertices.toLeft l hl
    rw [← (e.perm.map _).sum_eq,p.sectors t ht]
  sizes d hd := p.sizes d ((Plane.mem_darts _ _).mpr
    (h.edges.mem_iff.mpr ((Plane.mem_darts _ _).mp hd)))
  internal l hl := by
    obtain ⟨t,ht,e⟩ := h.inner.toLeft l hl
    obtain ⟨m,r,c⟩ := p.internal t ht
    refine ⟨fun d hd => m d (e.mem_iff.mpr hd),?_⟩
    obtain ⟨a,b,rfl,rfl⟩ := Plane.Outer.split_rotation e
    rw [Shape.boundary_append] at r c ⊢
    rw [rot_append] at r
    rw [rot_append,Int.add_comm,cyclicNoPair_rotate]
    exact ⟨r,c⟩
  cut := h.outer.symm.trans p.cut
  left_measured := p.left_measured
  right_measured := p.right_measured
  left_ok := p.left_ok
  right_ok := p.right_ok

theorem state (h : SameCut G H) {p : PartialShape G} {s : State u v}
    (hs : p.HasState s) : (h.copy p).HasState s := by
  obtain ⟨hk,hl,hr,⟨a,ha,ma⟩,⟨b,hb,mb⟩⟩ := hs
  exact ⟨hk,hl,hr,⟨a,h.order ha,ma⟩,b,h.order hb,mb⟩

end SameCut
end ConvexOrthogonal
