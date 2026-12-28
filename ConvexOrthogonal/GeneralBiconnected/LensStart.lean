import ConvexOrthogonal.GeneralBiconnected.LensStem

/-! §5.2, le:intrinsic-lens. Start the paired walk at either degree-one
pole. A path has no additional visit to its opposite pole. These are
the same regularity conditions used by the parallel compositions. -/

namespace ConvexOrthogonal.Lens.Boundary
variable {E : Type} {G : Plane E} {p : PartialShape G} {i o : Side E}
  {u v : PoleSpec (Dart E)} {a : PortRecord u} {b : PortRecord v}

private theorem port_single (h : p.MatchesAt o.start a) (len : u.inside.length = 1) :
    [o.start] ∈ G.vertices := by
  obtain ⟨head,m,n,hm,he⟩ := h.spec.1
  obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp (a.block_perm.length_eq.trans len)
  rw [hd] at head he
  have eq : d = o.start := Option.some.inj head
  subst d
  have hp : (m ++ n).Perm [o.start] := by rw [← he]; exact List.perm_append_comm
  exact List.perm_singleton.mp hp ▸ hm

theorem begin_walk (p : PartialShape G) (hf : G.FollowsRotation)
    (cut : G.outer = o.darts ++ i.darts ∨ G.outer = i.darts ++ o.darts)
    (mo : o.measured p.shape p.angle) (mi : i.measured p.shape p.angle)
    (ha : p.MatchesAt o.start a) (hb : p.MatchesAt i.start b)
    (single : u.inside.length = 1)
    (simple : G.SimpleFace i.darts) (end' : ∀ x ∈ o.darts, x ∉ b.block)
    (bad : ∃ x ∈ G.outer, Bad G x) : Sweep p i o.start o.rest := by
  have part : (o.darts ++ i.darts).Perm G.outer := by
    rcases cut with h | h
    · rw [h]
    · rw [h]; exact List.perm_append_comm
  have nd := part.symm.nodup p.partition.outer_nodup
  have step (x y) (h : CyclicNext (o.darts ++ i.darts) x y) : G.Successor x y := by
    apply hf G.outer (by simp)
    rcases cut with he | he
    · rw [he]; exact h
    · rw [he]; exact h.rotate
  have hv := port_single ha single
  obtain ⟨d,hd⟩ : ∃ d, i.darts.getLast? = some d :=
    ⟨_,List.getLast?_eq_some_getLast (by simp [Side.darts])⟩
  have last : i.darts.getLast? = some o.start.twin := by
    have hh : CyclicNext (o.darts ++ i.darts) d o.start := by
      apply CyclicNext.wrap
      · rw [List.getLast?_append,hd,Option.some_or]
      · rfl
    obtain ⟨l,hl,hn⟩ := step _ _ hh
    have eq := unique p.partition hl hv (next_mem hn).2 List.mem_cons_self
    have he : d.twin = o.start := List.mem_singleton.mp (eq ▸ (next_mem hn).1)
    rw [hd,← he]; simp [Dart.twin]
  refine ⟨?_,fun _ hx => part.mem_iff.mp hx,nd,last,mi,mo,?_,?_,?_⟩
  · intro x y he
    apply step
    obtain ⟨m,n,hm⟩ := he
    exact ⟨m,y::n,by simpa [Side.darts] using hm.symm,rfl⟩
  · intro l hl hy x hx hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨head,m,n,hv,he⟩ := hb.spec.1
      have pos : i.start ∈ n ++ m := by rw [he]; exact List.mem_of_mem_head? head
      have eq := unique p.partition hl hv hy (List.perm_append_comm.mem_iff.mp pos)
      exact end' x hm (by rw [← he]; exact List.perm_append_comm.mem_iff.mp (eq ▸ hx))
    · have eq := simple l hl i.start hy x hx List.mem_cons_self (List.mem_cons_of_mem _ hm)
      exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (eq.symm ▸ hm)
  · have hs : [o.start] ⊆ G.outer := by
      intro x hx
      exact part.mem_iff.mp (List.mem_append_left _ (by simp [Side.darts,List.mem_singleton.mp hx]))
    exact not_bad p.partition hv List.mem_cons_self hs (by simp)
      (part.mem_iff.mp (List.mem_append_right _ (List.mem_of_mem_getLast? last)))
  · obtain ⟨x,hx,bx⟩ := bad
    exact ⟨x,part.mem_iff.mpr hx,bx⟩

theorem Sweep.stem (h : Sweep p i o.start o.rest) :
    HasStem (i.word p.shape) (o.word p.shape) := by
  obtain ⟨B,pre,post,hi,ho⟩ := extract h
  change o.word p.shape = _ at ho
  rw [hi,ho]
  exact B.stem pre post

end ConvexOrthogonal.Lens.Boundary

