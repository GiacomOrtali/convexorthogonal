import ConvexOrthogonal.SeriesParallel.ParallelShape
import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-! §4.3, le:25. Both pole rotations are changed. All old visits except
the four arrivals at the chosen pole cuts keep the same successor. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H K : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {a : PortRecord ua} {b : PortRecord va} {tu tv : Join.Turn}
  {i k d : Dart E} {l : List (Dart E)}

private theorem to_next (h : List.IsInfix [i,k] l) : CyclicNext l i k := by
  obtain ⟨m,n,rfl⟩ := h
  exact ⟨m,k :: n,by simp,rfl⟩

private theorem target_mem (h : CyclicNext l i k) : k ∈ l := by
  obtain ⟨m,n,he,_⟩ := h.reverse
  rw [← List.mem_reverse,he]
  simp

private theorem extend (h : CyclicNext l i k) (head : l.head? = some d) (ne : k ≠ d)
    (keep : ∃ w ∈ K.vertices, List.IsInfix l w) :
    ∃ w ∈ K.vertices, CyclicNext w i k := by
  obtain ⟨m,n,rfl,ht⟩ := h
  cases n with
  | nil => exact False.elim (ne (Option.some.inj (ht.symm.trans head)))
  | cons z zs =>
    have e : z = k := Option.some.inj ht
    subst z
    obtain ⟨w,hw,hi⟩ := keep
    exact ⟨w,hw,to_next ((show List.IsInfix [i,k] _ from ⟨m,zs,by simp⟩).trans hi)⟩

structure Kept (c : Child p a b) (K : Plane E) : Prop where
  others : c.others ⊆ K.vertices
  U : ∃ w ∈ K.vertices, List.IsInfix a.block w
  V : ∃ w ∈ K.vertices, List.IsInfix b.block w

namespace Kept
variable {c : Child p a b} (h : Kept c K)
include h

theorem step (old : G.Successor i k)
    (hk : k ∈ p.right.rest ++ (p.left.rest ++ G.inner.flatten)) : K.Successor i k := by
  obtain ⟨w,hw,hstep⟩ := old
  obtain ⟨_,hu,hv⟩ := c.interior hk
  rcases List.mem_cons.mp (c.U.split.mem_iff.mp hw) with rfl | other
  · apply extend _ c.U.matchesAt.spec.1.1 hu h.U
    rw [← c.U.block]
    exact hstep.rotate
  rcases List.mem_cons.mp (c.split.mem_iff.mp other) with rfl | rest
  · apply extend _ c.V.matchesAt.spec.1.1 hv h.V
    rw [← c.V.block]
    exact hstep.rotate
  exact ⟨_,h.others rest,hstep⟩

theorem inner (hf : G.FollowsRotation) (hl : l ∈ G.inner)
    (hs : CyclicNext l i k) : K.Successor i k :=
  h.step (hf _ (List.mem_cons_of_mem _ hl) i k hs)
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨l,hl,target_mem hs⟩)))

theorem along (hf : G.FollowsRotation) {m : Side E} (hm : m = p.left ∨ m = p.right)
    (hs : List.IsInfix [i,k] m.darts) : K.Successor i k := by
  have he : k ∈ m.rest := by
    obtain ⟨a,b,e⟩ := hs
    cases a <;> simp only [Side.darts,List.nil_append,List.cons_append,List.cons.injEq] at e <;>
      simp [← e.2]
  apply h.step
  · apply hf G.outer List.mem_cons_self
    rw [p.cut]
    apply to_next
    rcases hm with rfl | rfl
    · exact hs.trans List.infix_append_right
    · exact hs.trans List.infix_append_left
  · rcases hm with rfl | rfl <;> simp [he]
end Kept

private theorem crossing {a : PortRecord ua} {b : PortRecord va}
    {d e : Dart E} {r t : Side E}
    (aMatch : p.MatchesAt d a) (bHead : b.block.head? = some e)
    (face : G.outer = r.darts ++ t.darts ∨ G.outer = t.darts ++ r.darts)
    (head : t.start = d) (hf : G.FollowsRotation)
    (vertex : a.block ++ b.block ∈ K.vertices ∨ b.block ++ a.block ∈ K.vertices)
    (last : r.darts.getLast? = some i) : K.Successor i e := by
  have old : G.Successor i d := by
    apply hf G.outer List.mem_cons_self
    have link : CyclicNext (t.darts ++ r.darts) i d := by
      apply CyclicNext.wrap
      · rw [List.getLast?_append,last,Option.some_or]
      · rw [← head]; rfl
    rcases face with h | h <;> rw [h]
    · exact link.rotate
    · exact link
  have arrive := PortRecord.arriving aMatch.spec.1 p.partition old
  have linked : CyclicNext (b.block ++ a.block) i.twin e := by
    apply CyclicNext.wrap
    · rw [List.getLast?_append,arrive,Option.some_or]
    · rw [List.head?_append,bHead,Option.some_or]
  rcases vertex with h | h
  · exact ⟨_,h,linked.rotate⟩
  · exact ⟨_,h,linked⟩

private theorem entering {r t : Side E} (hn : (r.darts ++ t.darts).Nodup)
    (step : CyclicNext (r.darts ++ t.darts) i k) (hk : k ∈ r.darts) :
    List.IsInfix [i,k] r.darts ∨ (t.darts.getLast? = some i ∧ k = r.start) := by
  have unique {z} (h : CyclicNext (r.darts ++ t.darts) z k) : z = i :=
    Route.next_unique ((List.reverse_perm _).symm.nodup hn) h.reverse step.reverse
  rcases List.mem_cons.mp hk with rfl | hm
  · have ne : t.darts ≠ [] := by simp [Side.darts]
    have last := List.getLast?_eq_some_getLast ne
    have eq := unique (CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl)
    exact .inr ⟨by rw [← eq]; exact last,rfl⟩
  obtain ⟨m,n,hm⟩ := List.mem_iff_append.mp hm
  have ne : r.start :: m ≠ [] := by simp
  obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  have link : List.IsInfix [(r.start :: m).getLast ne,k] r.darts := by
    refine ⟨w,n,?_⟩
    change w ++ _ ++ n = r.start :: r.rest
    rw [hm,← List.cons_append]
    conv => rhs; rw [hw]
    simp
  have eq := unique (to_next (link.trans List.infix_append_left))
  exact .inl (eq ▸ link)

private theorem faces {r t : Side E} (hn : (r.darts ++ t.darts).Nodup)
    (a : ∀ i k, List.IsInfix [i,k] r.darts → K.Successor i k)
    (b : ∀ i k, List.IsInfix [i,k] t.darts → K.Successor i k)
    (toR : ∀ i, t.darts.getLast? = some i → K.Successor i r.start)
    (toT : ∀ i, r.darts.getLast? = some i → K.Successor i t.start)
    (step : CyclicNext (r.darts ++ t.darts) i k) : K.Successor i k := by
  rcases List.mem_append.mp (target_mem step) with hr | ht
  · rcases entering hn step hr with h | ⟨last,rfl⟩
    · exact a i k h
    · exact toR _ last
  · rcases entering (List.perm_append_comm.nodup hn) step.rotate ht with h | ⟨last,rfl⟩
    · exact b i k h
    · exact toT _ last

namespace Gluing
variable (j : Gluing p q x y s tu tv)

theorem follows (ha : G.FollowsRotation) (hb : H.FollowsRotation) :
    j.graph.FollowsRotation := by
  have u : y.portU.block ++ x.portU.block ∈ j.graph.vertices := by rw [← j.atU.blocks]; simp [graph]
  have v : x.portV.block ++ y.portV.block ∈ j.graph.vertices := by rw [← j.atV.blocks]; simp [graph]
  have ka : Kept j.A j.graph := ⟨fun _ h => by simp [graph,h],
    ⟨_,u,List.infix_append_right⟩,⟨_,v,List.infix_append_left⟩⟩
  have kb : Kept j.B j.graph := ⟨fun _ h => by simp [graph,h],
    ⟨_,u,List.infix_append_left⟩,⟨_,v,List.infix_append_right⟩⟩
  intro l hl i k step
  rcases List.mem_cons.mp hl with rfl | hm
  · exact faces (r := q.right) (t := p.left) j.partitions.outer_nodup
      (fun _ _ => kb.along hb (.inr rfl)) (fun _ _ => ka.along ha (.inl rfl))
      (fun _ => crossing j.A.U.matchesAt j.B.U.matchesAt.spec.1.1 (.inr p.cut) rfl ha (.inr u))
      (fun _ => crossing j.B.V.matchesAt j.A.V.matchesAt.spec.1.1 (.inl q.cut) rfl hb (.inr v)) step
  rcases List.mem_cons.mp hm with rfl | other
  · have nd := j.partitions.walks.symm.nodup (Plane.darts_nodup _ j.disjoint)
    rw [List.flatten_cons,List.nodup_append] at nd
    have hn := nd.2.1
    change ((p.right.darts ++ q.left.darts) :: (G.inner ++ H.inner)).flatten.Nodup at hn
    rw [List.flatten_cons,List.nodup_append] at hn
    exact faces (r := p.right) (t := q.left) hn.1
      (fun _ _ => ka.along ha (.inr rfl)) (fun _ _ => kb.along hb (.inl rfl))
      (fun _ => crossing j.B.U.matchesAt j.A.U.matchesAt.spec.1.1 (.inr q.cut) rfl hb (.inl u))
      (fun _ => crossing j.A.V.matchesAt j.B.V.matchesAt.spec.1.1 (.inl p.cut) rfl ha (.inl v)) step
  rcases List.mem_append.mp other with hv | hv
  · exact ka.inner ha hv step
  · exact kb.inner hb hv step

end Gluing
end ConvexOrthogonal.Parallel
