import ConvexOrthogonal.GeneralBiconnected.ContextEmbedding

/-! §4.1 le:21(b). Pole blocks in an open disk. Only inclusion of
the component's edges, not totality of ambient labels, is needed. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open Plane SPQR
variable {E : Type} {G B : Plane E}
    (order : G.FollowsRotation) (part : G.Partitions) (subedges : B.edges ⊆ G.edges)
    (b : Parallel.Branch B)

private theorem darts_sub {a c : List E} (e : a ⊆ c) {x : Dart E}
    (m : x ∈ darts a) : x ∈ darts c :=
  (mem_darts x _).mpr (e ((mem_darts x _).mp m))

variable (car : G.Carried B b.left b.right) (f : B.FollowsRotation)

include order part subedges car f in
theorem blocks :
    (∃ t ∈ G.vertices, CyclicFactor b.U.darts t) ∧
    (∃ t ∈ G.vertices, CyclicFactor b.V.darts t) := by
  have cut : B.outer = b.right.darts ++ b.left.darts := by
    rw [b.U.cut,b.leftU,b.rightU]
  have pull (a : Series.Branch B)
      (hl : b.left.start ∉ a.tail) (hr : b.right.start ∉ a.tail) :
      ∃ t ∈ G.vertices, CyclicFactor a.darts t := by
    have rot : (a.before ++ a.after).IsRotated (a.d :: a.tail) := by
      rw [← a.block]; exact List.isRotated_append
    exact car.block order part a.partition f cut (a.split.mem_iff.mpr List.mem_cons_self)
      rot (darts_sub subedges (a.vertices.mem_iff.mp (List.mem_append_left _ List.mem_cons_self))) hl hr
  constructor
  · apply pull
    · exact fun h => b.outside (List.mem_cons_of_mem _ h)
    · rw [← b.startU]
      exact fun h => (b.U.tail_fact h).2 rfl
  · apply pull
    · rw [← b.startV]
      exact fun h => (b.V.tail_fact h).2 rfl
    · rw [← b.startU]
      exact fun h => b.disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ h) rfl

include order part subedges car f in
theorem whole {l} (m : l ∈ b.others) (ne : l ≠ []) :
    ∃ t ∈ G.vertices, l.IsRotated t := by
  obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
  have cut : B.outer = b.right.darts ++ b.left.darts := by
    rw [b.U.cut,b.leftU,b.rightU]
  have mb : x :: ys ∈ B.vertices := b.U.split.mem_iff.mpr (List.mem_cons_of_mem _
    (b.split.mem_iff.mpr (List.mem_cons_of_mem _ m)))
  have diff {z} (mz : z ∈ x :: ys) : z ≠ b.left.start ∧ z ≠ b.right.start := by
    rw [← b.startV,← b.startU]
    exact (b.other m mz).symm
  obtain ⟨t,mt,sub⟩ := car.block order part b.U.partition f cut mb (.refl _)
    (darts_sub subedges (b.U.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,mb,List.mem_cons_self⟩)))
    (fun h => (diff (List.mem_cons_of_mem _ h)).1 rfl)
    (fun h => (diff (List.mem_cons_of_mem _ h)).2 rfl)
  have carry (i j) (step : CyclicNext t i j) (hi : i ∈ x :: ys) : j ∈ x :: ys := by
    obtain ⟨k,hk,h⟩ := Route.next_exists hi
    obtain ⟨v,mv,e⟩ := car.transfer order b.U.partition f cut mb h (diff hk).1 (diff hk).2
    rwa [Route.across_blocks (part.vertices.symm.nodup (darts_nodup _ part.unique))
      mt mv step e]
  have all := Route.close_next (· ∈ x :: ys) carry (sub.subset List.mem_cons_self)
    (List.mem_cons_self (a := x) (l := ys))
  have r := sub.retained (fun _ => true) (Lens.Boundary.nodup part mt)
    (fun _ _ => rfl) (fun i h _ => all i h)
  exact ⟨_,mt,by simpa using r⟩


variable {p i : Item E}

theorem contains {l t} (k : Segment p l t) : p.1.ContainsPath l.darts := by
  rcases k with ⟨_,s⟩ | ⟨_,s⟩ | ⟨_,w,m,a,r,k⟩
  · have path : p.1.ContainsWalk p.1.outer := ⟨_,List.mem_cons_self,.refl _⟩
    exact path.path.infix (p.2.cut.symm ▸ s.trans List.infix_append_right)
  · have path : p.1.ContainsWalk p.1.outer := ⟨_,List.mem_cons_self,.refl _⟩
    exact path.path.infix (p.2.cut.symm ▸ s.trans List.infix_append_left)
  · exact (show p.1.ContainsWalk a from ⟨_,List.mem_cons_of_mem _ m,r.symm⟩).path.infix k

theorem carried (h : Inherits p i) : p.1.Carried i.1 i.2.left i.2.right := by
  refine ⟨contains h.left,contains h.right,?_⟩
  intro l m
  obtain ⟨w,n,r⟩ := h.inner _ m
  exact ⟨_,List.mem_cons_of_mem _ n,r.symm⟩

end ConvexOrthogonal.Oracle.Seam.OpenDisk
