import ConvexOrthogonal.GeneralBiconnected.Inherits
import ConvexOrthogonal.SeriesParallel.SameCut

/-! §4 le:22. The subword assertions follow from the positions
of darts even when the containing face was cyclically shifted.
Only the two initial sectors can change on restriction. -/
namespace ConvexOrthogonal.SPQR
variable {E : Type} {p x : Item E} {a : Side E} {t : PathType}

def Subword (p : Item E) (w : Word) (t : PathType) : Prop :=
  (t = p.2.kind.left ∧ List.IsInfix w p.2.L) ∨
  (t = p.2.kind.right ∧ List.IsInfix w p.2.R) ∨
  (t = .I ∧ ∃ f ∈ p.1.inner, CyclicFactor w (p.2.shape.boundary f))

theorem Segment.word (h : Segment p a t) : Subword p (a.word p.2.shape) t := by
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f,m,l,rot,sub⟩
  · exact .inl ⟨e,Side.in_side f⟩
  · exact .inr (.inl ⟨e,Side.in_side f⟩)
  obtain ⟨u,v,rfl,rfl⟩ := Plane.Outer.split_rotation rot
  have hh := Side.in_boundary (s:=p.2.shape) sub
  rw [Shape.boundary_append] at hh
  exact .inr (.inr ⟨e,_,m,_,_,Shape.boundary_append ..,hh⟩)

theorem Inherits.words (h : Inherits p x) :
    Subword p x.2.L x.2.kind.left ∧ Subword p x.2.R x.2.kind.right := by
  rw [PartialShape.L,PartialShape.R,h.shape]
  exact ⟨h.left.word,h.right.word⟩

theorem Subword.limit {w : Word} (h : Subword p w t) (small : Oracle.Small p)
    (out : t = .O) : caps w ≤ 3 := by
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,_⟩
  · exact (caps_infix_le f).trans (small.1 (e.symm.trans out))
  · exact (caps_infix_le f).trans (small.2 (e.symm.trans out))
  · cases e.symm.trans out

theorem Inherits.small (h : Inherits p x) (small : Oracle.Small p) : Oracle.Small x :=
  ⟨h.words.1.limit small,h.words.2.limit small⟩

private theorem next_inside {a b : Side E} (h : List.IsInfix a.darts b.darts) :
    a.rest ⊆ b.rest := by
  obtain ⟨m,n,he⟩ := h
  intro d hd
  cases m <;> simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he <;>
    simp [← he.2,hd]

theorem Segment.measure (h : Segment p a t) : a.measured p.2.shape p.2.angle := by
  rcases h with ⟨_,f⟩ | ⟨_,f⟩ | ⟨_,f,m,l,rot,sub⟩
  · exact fun d hd => p.2.left_measured _ (next_inside f hd)
  · exact fun d hd => p.2.right_measured _ (next_inside f hd)
  exact fun d hd => (p.2.internal _ m).1 d (rot.mem_iff.mpr (sub.subset (List.mem_cons_of_mem _ hd)))

theorem Inherits.angles (h : Inherits p x) (d : Dart E) (hd : d ∈ Plane.darts x.1.edges)
    (hl : d ≠ x.2.left.start) (hr : d ≠ x.2.right.start) : x.2.angle d = p.2.angle d := by
  have m := x.2.partition.walks.mem_iff.mpr hd
  rw [List.flatten_cons,x.2.cut] at m
  rcases List.mem_append.mp m with a | b
  · rcases List.mem_append.mp a with a | a
    · have r := (List.mem_cons.mp a).resolve_left hr
      rw [x.2.right_measured d r,h.right.measure d r,h.shape]
    · have l := (List.mem_cons.mp a).resolve_left hl
      rw [x.2.left_measured d l,h.left.measure d l,h.shape]
  obtain ⟨f,hf,fd⟩ := List.mem_flatten.mp b
  obtain ⟨g,hg,e⟩ := h.inner _ hf
  rw [(x.2.internal _ hf).1 d fd,(p.2.internal _ hg).1 d (e.mem_iff.mpr fd),h.shape]

theorem Segment.copy {G H : Plane E} (same : SameCut G H) {z : PartialShape G}
    (h : Segment ⟨H,same.copy z⟩ a t) : Segment ⟨G,z⟩ a t := by
  rcases h with e | e | ⟨e,f,m,l,r,s⟩
  · exact .inl e
  · exact .inr (.inl e)
  obtain ⟨g,hg,v⟩ := same.inner.toLeft _ m
  exact .inr (.inr ⟨e,g,hg,l,v.trans r,s⟩)

theorem Inherits.copy {G H : Plane E} (same : SameCut G H) {z : PartialShape G}
    (h : Inherits ⟨H,same.copy z⟩ x) : Inherits ⟨G,z⟩ x := by
  refine ⟨h.shape,fun _ m => same.edges.mem_iff.mpr (h.edges m),?_,h.left.copy same,h.right.copy same⟩
  intro f m
  obtain ⟨l,hl,r⟩ := h.inner f m
  obtain ⟨g,hg,v⟩ := same.inner.toLeft _ hl
  exact ⟨g,hg,v.trans r⟩

end ConvexOrthogonal.SPQR
