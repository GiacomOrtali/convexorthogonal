import ConvexOrthogonal.SeriesParallel.SeriesGluing
import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-! §4.2, le:24, combinatorial embedding. Reordering the outer walk
exhibits it as the concatenation of the two old walks, each starting
at w. Exactly its two crossing steps change. These are precisely the
two changed successors at the identified vertex. -/

namespace ConvexOrthogonal.Series
section
variable {D : Type} {a b : List D} {x y d e : D}

private theorem internal_step (h : List.IsInfix [x,y] a) : CyclicNext a x y := by
  obtain ⟨m,n,rfl⟩ := h
  exact ⟨m,y::n,by simp,rfl⟩

private theorem not_first (h : List.IsInfix [x,y] a) (hn : a.Nodup) (hd : a.head? = some d) :
    y ≠ d := by
  obtain ⟨m,n,rfl⟩ := h
  rw [List.append_assoc,List.nodup_append] at hn
  cases m with
  | nil =>
    have : x = d := Option.some.inj hd
    exact fun eq => (List.nodup_cons.mp hn.2.1).1 (by simp [this,eq])
  | cons u m =>
    have : u = d := Option.some.inj hd
    exact fun eq => hn.2.2 u (by simp) y (by simp) (this.trans eq.symm)

private theorem continuous (h : CyclicNext a x y) (hd : a.head? = some d) (hne : y ≠ d) :
    CyclicNext (a ++ b) x y := by
  obtain ⟨s,t,rfl,ht⟩ := h
  cases t with
  | nil => exact False.elim (hne (Option.some.inj (ht.symm.trans hd)))
  | cons z zs =>
    have := Option.some.inj ht
    subst z
    exact ⟨s,y::(zs ++ b),by simp,rfl⟩

private theorem crossing (h : CyclicNext a x d) (hd : a.head? = some d) (hn : a.Nodup)
    (he : b.head? = some e) : CyclicNext (a ++ b) x e := by
  obtain ⟨s,t,rfl,ht⟩ := h
  cases t with
  | nil =>
    obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp he
    exact ⟨s,e::u,by simp [hu],rfl⟩
  | cons z zs =>
    have := Option.some.inj ht
    subst z
    exact False.elim (not_first (x:=x) (y:=d) ⟨s,zs,by simp⟩ hn hd rfl)

private theorem classify (h : CyclicNext (a ++ b) x y)
    (hd : a.head? = some d) (he : b.head? = some e) :
    List.IsInfix [x,y] a ∨ List.IsInfix [x,y] b ∨
    (a.getLast? = some x ∧ y = e) ∨ (b.getLast? = some x ∧ y = d) := by
  obtain ⟨m,n,hm,hn⟩ := h
  rcases List.append_eq_append_iff.mp hm with ⟨z,rfl,rfl⟩ | ⟨z,rfl,hz⟩
  · cases n with
    | nil =>
      simp only [List.nil_append,List.append_assoc,List.head?_append,hd,Option.some_or] at hn
      exact .inr (.inr (.inr ⟨by simp, (Option.some.inj hn).symm⟩))
    | cons u n =>
      have := Option.some.inj hn
      subst u
      exact .inr (.inl ⟨z,n,by simp⟩)
  cases z with
  | nil =>
    rw [List.nil_append] at hz
    subst b
    cases n with
    | nil =>
      rw [List.append_nil] at hd
      simp only [List.nil_append,List.head?_append,hd,Option.some_or] at hn
      exact .inr (.inr (.inr ⟨rfl,(Option.some.inj hn).symm⟩))
    | cons u n =>
      have := Option.some.inj hn
      subst u
      exact .inr (.inl ⟨[],n,rfl⟩)
  | cons u z =>
    rw [List.cons_append, List.cons.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    cases z with
    | nil =>
      simp only [List.nil_append,List.append_assoc,List.head?_append,he,Option.some_or] at hn
      exact .inr (.inr (.inl ⟨by simp,(Option.some.inj hn).symm⟩))
    | cons v z =>
      have := Option.some.inj hn
      subst v
      exact .inl ⟨m,z,by simp⟩
end

variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {w w' : PoleSpec (Dart E)} {a : PortRecord w} {b : PortRecord w'}
  {d e x y : Dart E} {l r : Join.Turn}

/-- All steps entering an unchanged dart remain steps in the parent. -/
private theorem Piece.carry (c : Piece p d a) (keep : c.others ⊆ H.vertices)
    (extend : ∀ i j, CyclicNext a.block i j → j ≠ d → ∃ v ∈ H.vertices, CyclicNext v i j)
    (h : G.Successor x y) (hne : y ≠ d) : H.Successor x y := by
  obtain ⟨v,hv,hn⟩ := h
  rcases List.mem_cons.mp (c.split.mem_iff.mp hv) with rfl | hv'
  · apply extend _ _ _ hne
    rw [← c.block]
    exact hn.rotate
  exact ⟨v,keep hv',hn⟩

private theorem Piece.into (c : Piece p d a) (h : G.Successor x d) :
    CyclicNext a.block x.twin d := by
  obtain ⟨v,hv,hn⟩ := h
  rcases List.mem_cons.mp (c.split.mem_iff.mp hv) with rfl | hv'
  · rw [← c.block]
    exact hn.rotate
  have hd : d ∈ v := by
    obtain ⟨m,n,hm,_⟩ := hn.reverse
    rw [← List.mem_reverse,hm]
    simp
  exact False.elim ((c.other hv' hd).2 rfl)

private theorem Piece.inner (c : Piece p d a) (carry : ∀ x y, G.Successor x y → y ≠ d →
    H.Successor x y) (hf : G.FollowsRotation) {v : List (Dart E)} (hv : v ∈ G.inner)
    (step : CyclicNext v x y) : H.Successor x y := by
  have hy : y ∈ v := by
    obtain ⟨m,n,hm,_⟩ := step.reverse
    rw [← List.mem_reverse,hm]
    simp
  exact carry x y (hf _ (List.mem_cons_of_mem _ hv) x y step)
    (c.interior (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨v,hv,hy⟩)))).2

namespace Gluing
variable (j : Gluing p q a b l r)

theorem follows (ha : G.FollowsRotation) (hb : H.FollowsRotation) :
    j.graph.FollowsRotation := by
  have hv : a.block ++ b.block ∈ j.graph.vertices := by simp [graph]
  have keepA : j.A.others ⊆ j.graph.vertices :=
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have keepB : j.B.others ⊆ j.graph.vertices :=
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hda := j.A.matchesAt.spec.1.1
  have hdb := j.B.matchesAt.spec.1.1
  have ca (x y) (h : G.Successor x y) (hne : y ≠ p.left.start) : j.graph.Successor x y :=
    j.A.carry keepA (fun _ _ hn hd => ⟨_,hv,continuous hn hda hd⟩) h hne
  have cb (x y) (h : H.Successor x y) (hne : y ≠ q.right.start) : j.graph.Successor x y :=
    j.B.carry keepB (fun _ _ hn hd => ⟨_,hv,(continuous hn hdb hd).rotate⟩) h hne
  intro v hmem x y step
  rcases List.mem_cons.mp hmem with rfl | hinner
  · let A := p.left.darts ++ p.right.darts
    let B := q.right.darts ++ q.left.darts
    have sa : A.head? = some p.left.start := rfl
    have sb : B.head? = some q.right.start := rfl
    have na : A.Nodup := List.perm_append_comm.nodup
      (p.cut ▸ p.partition.outer_nodup : (p.right.darts ++ p.left.darts).Nodup)
    have nb : B.Nodup := by unfold B; rw [← q.cut]; exact q.partition.outer_nodup
    have fa {u v} (h : CyclicNext A u v) : G.Successor u v := by
      apply ha G.outer (by simp)
      rw [p.cut]
      exact h.rotate
    have fb {u v} (h : CyclicNext B u v) : H.Successor u v := by
      apply hb H.outer (by simp)
      rw [q.cut]
      exact h
    have hs : CyclicNext (A ++ B) x y := by
      have h : CyclicNext ((p.right.darts ++ B) ++ p.left.darts) x y := by
        simpa only [graph,Side.linked_darts,B,List.append_assoc] using step
      simpa only [A,List.append_assoc] using h.rotate
    rcases classify hs sa sb with ia | ib | ⟨last,rfl⟩ | ⟨last,rfl⟩
    · exact ca _ _ (fa (internal_step ia)) (not_first ia na sa)
    · exact cb _ _ (fb (internal_step ib)) (not_first ib nb sb)
    · have h := j.A.into (fa (CyclicNext.wrap last sa))
      exact ⟨_,hv,crossing h hda (List.nodup_append.mp a.nodup).1 hdb⟩
    · have h := j.B.into (fb (CyclicNext.wrap last sb))
      exact ⟨_,hv,(crossing h hdb (List.nodup_append.mp b.nodup).1 hda).rotate⟩
  rcases List.mem_append.mp hinner with hv | hv
  · exact j.A.inner ca ha hv step
  · exact j.B.inner cb hb hv step

end Gluing
end ConvexOrthogonal.Series

