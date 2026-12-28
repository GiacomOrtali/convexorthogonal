import ConvexOrthogonal.SeriesParallel.ChainRecognition

/-! §4.2, le:23. Any regular partial representation without internal
faces, including the one-edge case, admits the chain interpretation.
Changes of cuts on degree-two vertex lists are immaterial. -/

namespace ConvexOrthogonal.Chain
open PartialShape
variable {E : Type} {G : Plane E} {l r : Side E} {p : PartialShape G}
  {u v : PoleSpec (Dart E)} {s : State u v}

private theorem OneFace.one (h : OneFace G l r) {d : Dart E} {a : PortRecord u}
    (m : p.MatchesAt d a) (hd : d = l.start ∨ d = r.start) : u.inside = [d] := by
  obtain ⟨head,i,j,hi,eq⟩ := m.spec.1
  have pm : (i ++ j).Perm u.inside := by
    apply List.perm_append_comm.trans
    rw [eq]
    exact a.block_perm
  have hm : d ∈ i ++ j :=
    List.perm_append_comm.mem_iff.mp (by rw [eq]; exact List.mem_of_mem_head? head)
  have he (x) (hx : x ∈ u.inside) := h.pole hi (pm.mem_iff.mpr hx) hm hd
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mp u.distinct).1
    (by simp : [d].Nodup)).mpr
  intro x
  rw [List.mem_singleton]
  exact ⟨he _,fun e => e ▸ pm.mem_iff.mp hm⟩

theorem oneFace (p : PartialShape G) (reg : G.RegularBoundary p.left p.right)
    (rot : G.FollowsRotation) (inner : G.inner = []) : OneFace G p.left p.right :=
  ⟨p.partition,rot,inner,p.cut,reg⟩

theorem recognize (hs : p.HasState s) (reg : Parallel.RegularSides p s.portU s.portV)
    (rot : G.FollowsRotation) (inner : G.inner = []) :
    ∃ c : Path E, SameCut G c.graph ∧ c.Ports u v ∧ p.left = c.left ∧ p.right = c.right ∧
      Realizes 4 c.left.rest.length s (c.readout p.shape) ∧
      (c.readout p.shape).left = p.L ∧ (c.readout p.shape).right = p.R ∧
      (c.readout p.shape).cost = G.cost p.shape := by
  have h := oneFace p (reg.boundary hs.2.2.2.1 hs.2.2.2.2) rot inner
  have ports : h.path.Ports u v :=
    ⟨(h.one hs.2.2.2.1 (.inr rfl)).trans (congrArg (fun x : Side E => [x.start]) h.right),
     h.one hs.2.2.2.2 (.inl rfl)⟩
  have cut := h.same p.euler (by
    intro l hl eq
    have := p.sectors _ hl
    simp [eq] at this)
  obtain ⟨ha,el,er,ec⟩ := h.path.lists.expose ports rfl h.right (cut.state hs)
  exact ⟨h.path,cut,ports,rfl,h.right,ha,el,er,ec.trans (cut.cost p.shape).symm⟩

theorem realize_on {c : Path E} (cut : SameCut G c.graph) (ports : c.Ports u v)
    {k : Nat} {a : Assignment} (ha : Realizes k c.left.rest.length s a) :
    ∃ p : PartialShape G, p.left = c.left ∧ p.right = c.right ∧ p.HasState s ∧
      c.readout p.shape = a ∧ p.L = a.left ∧ p.R = a.right ∧ G.cost p.shape = a.cost := by
  obtain ⟨p,hl,hr,hs,eq,el,er,ec⟩ := c.lists.realize ports ha
  exact ⟨cut.symm.copy p,hl,hr,cut.symm.state hs,eq,el,er,(cut.cost _).trans ec⟩

end ConvexOrthogonal.Chain
