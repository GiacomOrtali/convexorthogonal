import ConvexOrthogonal.SeriesParallel.ParallelPorts
import ConvexOrthogonal.SeriesParallel.SeriesChild

/-! §4.3, le:25. Cutting out both pole blocks of a child. Only the two
angles at the first darts of the blocks can change. In particular the
two side words include all the original bends, with their original order. -/
namespace ConvexOrthogonal.Parallel
open Series PartialShape
variable {E : Type} {G : Plane E} {p : PartialShape G} {u v : PoleSpec (Dart E)}
  {a : PortRecord u} {b : PortRecord v} {z : Shape E} {f : Dart E → Int}

structure Child (p : PartialShape G) (a : PortRecord u) (b : PortRecord v) where
  U : Piece p p.right.start a
  V : Piece p p.left.start b
  others : List (List (Dart E))
  split : U.others.Perm ((V.before ++ V.after) :: others)

/-- The two poles represent distinct vertices of the expansion. -/
theorem child_exists (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b)
    (sep : p.left.start ∉ a.block) : Nonempty (Child p a b) := by
  obtain ⟨U⟩ := piece_exists hu (.inr rfl)
  obtain ⟨V⟩ := piece_exists hv (.inl rfl)
  have old := U.split.mem_iff.mp (V.split.mem_iff.mpr List.mem_cons_self)
  rcases List.mem_cons.mp old with same | member
  · have hm := V.mem
    rw [← V.block] at hm
    have hm' := List.perm_append_comm.mem_iff.mp hm
    rw [same] at hm'
    exact False.elim (sep (by rw [← U.block]; exact List.perm_append_comm.mem_iff.mp hm'))
  · obtain ⟨x,y,h⟩ := List.mem_iff_append.mp member
    exact ⟨U,V,x ++ y,by rw [h]; exact List.perm_middle⟩

namespace Child
variable (c : Child p a b)
include c

theorem vertices :
    ((a.block ++ b.block) ++ c.others.flatten).Perm (Plane.darts G.edges) := by
  have hh := c.split.flatten
  rw [List.flatten_cons] at hh
  have hb : (b.block ++ c.others.flatten).Perm c.U.others.flatten := by
    rw [← c.V.block]
    exact (List.perm_append_comm.append_right _).trans hh.symm
  rw [List.append_assoc]
  exact (hb.append_left a.block).trans c.U.vertices

theorem euler : c.others.length + G.inner.length + 1 = G.edges.length := by
  have := c.U.euler
  have h := c.split.length_eq
  rw [List.length_cons] at h
  omega

theorem distinct : ∀ x ∈ a.block, ∀ y ∈ b.block, x ≠ y := by
  have hn := c.vertices.symm.nodup (Plane.darts_nodup _ p.partition.unique)
  exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2

theorem other {w} (hw : w ∈ c.others) {x} (hx : x ∈ w) :
    x.1 ∈ G.edges ∧ x ≠ p.right.start ∧ x ≠ p.left.start := by
  have hm := List.mem_flatten.mpr ⟨w,hw,hx⟩
  have hn := c.vertices.symm.nodup (Plane.darts_nodup _ p.partition.unique)
  have dis := (List.nodup_append.mp hn).2.2
  exact ⟨(Plane.mem_darts _ _).mp (c.vertices.mem_iff.mp (List.mem_append_right _ hm)),
    (dis _ (List.mem_append_left _ c.U.mem) _ hm).symm,
    (dis _ (List.mem_append_right _ c.V.mem) _ hm).symm⟩

theorem interior {x} (hx : x ∈ p.right.rest ++ (p.left.rest ++ G.inner.flatten)) :
    x.1 ∈ G.edges ∧ x ≠ p.right.start ∧ x ≠ p.left.start :=
  ⟨(c.U.interior hx).1,(c.U.interior hx).2,(c.V.interior hx).2⟩
end Child

structure Copy (p : PartialShape G) (z : Shape E) (f : Dart E → Int) : Prop where
  bends : ∀ e ∈ G.edges, z.bends e = p.shape.bends e
  rest : ∀ d : Dart E, d.1 ∈ G.edges → d ≠ p.right.start → d ≠ p.left.start →
    f d = p.angle d ∧ z.sector d = p.shape.sector d

namespace Copy
variable (h : Copy p z f) (c : Child p a b)
include h

theorem turns {d : Dart E} (hd : d.1 ∈ G.edges) :
    z.turns d = p.shape.turns d := by rw [Shape.turns,Shape.turns,h.bends d.1 hd]

theorem sizes (uBound : 1 ≤ f p.right.start ∧ f p.right.start ≤ 4)
    (vBound : 1 ≤ f p.left.start ∧ f p.left.start ≤ 4)
    {d : Dart E} (hd : d.1 ∈ G.edges) : 1 ≤ f d ∧ f d ≤ 4 := by
  by_cases hu : d = p.right.start
  · rwa [hu]
  by_cases hv : d = p.left.start
  · rwa [hv]
  rw [(h.rest d hd hu hv).1]
  exact p.sizes _ ((Plane.mem_darts _ _).mpr hd)

include c

theorem vertex {w} (hw : w ∈ c.others) : (w.map f).sum = 4 := by
  have eq : w.map f = w.map p.angle := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨he,hu,hv⟩ := c.other hw hx
    exact (h.rest x he hu hv).1
  rw [eq]
  exact p.sectors w (c.U.split.mem_iff.mpr
    (List.mem_cons_of_mem _ (c.split.mem_iff.mpr (List.mem_cons_of_mem _ hw))))

theorem internal {w} (hw : w ∈ G.inner) :
    (∀ x ∈ w, f x = sectorSize (z.sector x)) ∧ Join.Closed .I (z.boundary w) := by
  obtain ⟨hm,hr⟩ := p.internal w hw
  have eq (x) (hx : x ∈ w) :
      f x = p.angle x ∧ z.sector x = p.shape.sector x ∧ z.turns x = p.shape.turns x := by
    obtain ⟨he,hu,hv⟩ := c.interior (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨w,hw,hx⟩)))
    exact ⟨(h.rest x he hu hv).1,(h.rest x he hu hv).2,h.turns he⟩
  have hb : z.boundary w = p.shape.boundary w := by
    unfold Shape.boundary
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    rw [Shape.chunk, Shape.chunk,(eq x hx).2.1,(eq x hx).2.2]
  rw [hb]
  exact ⟨fun x hx => by rw [(eq x hx).1,(eq x hx).2.1,hm x hx],hr⟩

theorem side {s : Side E} (hs : s = p.left ∨ s = p.right) :
    s.word z = s.word p.shape ∧ s.measured z f := by
  have rest (x) (hx : x ∈ s.rest) : f x = p.angle x ∧ z.sector x = p.shape.sector x := by
    have hm : x ∈ p.right.rest ++ (p.left.rest ++ G.inner.flatten) := by
      rcases hs with rfl | rfl <;> simp [hx]
    obtain ⟨he,hu,hv⟩ := c.interior hm
    exact h.rest _ he hu hv
  have inh : s.Inherited z p.shape := by
    refine ⟨?_,fun x hx => (rest x hx).2⟩
    intro x hx
    apply h.turns
    apply (Plane.mem_darts _ _).mp
    apply p.partition.walks.mem_iff.mp
    refine List.mem_flatten.mpr ⟨G.outer,by simp,?_⟩
    rw [p.cut]
    rcases hs with rfl | rfl <;> simp [hx]
  have measure : s.measured p.shape p.angle := by
    rcases hs with rfl | rfl
    · exact p.left_measured
    · exact p.right_measured
  exact ⟨inh.word_eq,fun x hx => by rw [(rest x hx).1,(rest x hx).2,measure x hx]⟩

theorem inside :
    (∀ x ∈ a.block.drop 1, f x = p.angle x) ∧
    (∀ x ∈ b.block.drop 1, f x = p.angle x) := by
  obtain ⟨u,eu⟩ := List.head?_eq_some_iff.mp c.U.matchesAt.spec.1.1
  obtain ⟨v,ev⟩ := List.head?_eq_some_iff.mp c.V.matchesAt.spec.1.1
  have nu := (List.nodup_append.mp a.nodup).1
  have nv := (List.nodup_append.mp b.nodup).1
  rw [eu,List.nodup_cons] at nu
  rw [ev,List.nodup_cons] at nv
  constructor
  · intro x hx
    have hm := List.mem_of_mem_drop hx
    have he := (Plane.mem_darts _ _).mp (c.U.vertices.mem_iff.mp (List.mem_append_left _ hm))
    rw [eu] at hx
    exact (h.rest _ he (fun e => nu.1 (e ▸ hx)) (c.distinct _ hm _ c.V.mem)).1
  · intro x hx
    have hm := List.mem_of_mem_drop hx
    have he := (Plane.mem_darts _ _).mp (c.V.vertices.mem_iff.mp (List.mem_append_left _ hm))
    rw [ev] at hx
    exact (h.rest _ he (c.distinct _ c.U.mem _ hm).symm (fun e => nv.1 (e ▸ hx))).1

end Copy
end ConvexOrthogonal.Parallel
