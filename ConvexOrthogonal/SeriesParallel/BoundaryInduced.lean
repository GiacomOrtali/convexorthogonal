import ConvexOrthogonal.SeriesParallel.BoundaryCarry

/-! §4.1 le:boundary-faces. Recover the actual rotation at each
vertex of a carried expansion. Only the two marked successors can
differ. The internal order of both pole blocks is unchanged. -/
namespace ConvexOrthogonal.Plane
open PartialShape
variable {E : Type} {G B : Plane E} {l r : Side E} {x y : Dart E}
    {a b : List (Dart E)}

theorem ContainsPath.along (h : G.ContainsPath a) (f : G.FollowsRotation) :
    Route.Along G.Successor a := by
  obtain ⟨_,m,s,t,rfl,inf⟩ := h
  exact fun i j p => f _ m i j (Route.along_rotate _ _ i j (p.trans inf))

theorem ContainsWalk.step (h : G.ContainsWalk a) (f : G.FollowsRotation)
    (s : CyclicNext a x y) : G.Successor x y := by
  obtain ⟨_,m,e⟩ := h
  obtain ⟨u,v,rfl,rfl⟩ := Outer.split_rotation e
  exact f _ m _ _ s.rotate

private theorem next_pair (p : List.IsInfix [x,y] a) : CyclicNext a x y := by
  obtain ⟨u,v,rfl⟩ := p
  exact ⟨u,y::v,by simp,rfl⟩

private theorem pair_at {p : Side E} (h : y ∈ p.rest) :
    ∃ i, List.IsInfix [i,y] p.darts := by
  obtain ⟨m,n,e⟩ := List.mem_iff_append.mp h
  have ne : p.start :: m ≠ [] := by simp
  obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  refine ⟨(p.start :: m).getLast ne,w,n,?_⟩
  change w ++ _ ++ n = p.start :: p.rest
  rw [e,← List.cons_append]
  conv => rhs; rw [hw]
  simp

theorem Carried.transfer (h : G.Carried B l r) (f : G.FollowsRotation)
    (p : B.Partitions) (u : B.FollowsRotation) (cut : B.outer = r.darts ++ l.darts)
    (aB : a ∈ B.vertices) (s : CyclicNext a x y)
    (ne : y ≠ l.start) (nr : y ≠ r.start) : ∃ t ∈ G.vertices, CyclicNext t x y := by
  have mem : y ∈ a := by
    obtain ⟨_,_,e,_⟩ := s.reverse
    rw [← List.mem_reverse,e]; simp
  have old := p.walks.mem_iff.mpr (p.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,aB,mem⟩))
  have prior : ∃ i, B.Successor i y ∧ G.Successor i y := by
    obtain ⟨k,m,hit⟩ := List.mem_flatten.mp old
    rcases List.mem_cons.mp m with rfl | m
    · rw [cut] at hit
      have ofPair (t : Side E) (i : y ∈ t.rest) (path : G.ContainsPath t.darts)
          (sub : List.IsInfix t.darts B.outer) : ∃ k, B.Successor k y ∧ G.Successor k y := by
        obtain ⟨k,step⟩ := pair_at i
        exact ⟨k,u _ List.mem_cons_self _ _ (next_pair (step.trans sub)),path.along f _ _ step⟩
      rcases List.mem_append.mp hit with v|v
      · exact ofPair r ((List.mem_cons.mp v).resolve_left nr) h.right
          (by rw [cut]; exact List.infix_append_left)
      exact ofPair l ((List.mem_cons.mp v).resolve_left ne) h.left
        (by rw [cut]; exact List.infix_append_right)
    obtain ⟨i,_,step⟩ := Route.next_exists (List.mem_reverse.mpr hit)
    have back : CyclicNext k i y := by simpa using step.reverse
    exact ⟨i,u _ (List.mem_cons_of_mem _ m) _ _ back,(h.inner _ m).step f back⟩
  obtain ⟨i,⟨t,mt,st⟩,g⟩ := prior
  have e : x = i.twin := CyclicNext.predecessor_unique
    (p.vertices.symm.nodup (darts_nodup _ p.unique)) aB mt s st
  rw [e]; exact g

theorem Carried.block (h : G.Carried B l r) (f : G.FollowsRotation) (g : G.Partitions)
    (p : B.Partitions) (u : B.FollowsRotation) (cut : B.outer = r.darts ++ l.darts)
    (aB : a ∈ B.vertices) (rot : a.IsRotated (x :: b)) (xg : x ∈ darts G.edges)
    (nl : l.start ∉ b) (nr : r.start ∉ b) : ∃ t ∈ G.vertices, CyclicFactor (x :: b) t := by
  let next := fun x y => ∃ t ∈ G.vertices, CyclicNext t x y
  have nd := p.vertices.symm.nodup (darts_nodup _ p.unique)
  obtain ⟨m,n,e⟩ := List.mem_iff_append.mp aB
  rw [e,List.flatten_append,List.flatten_cons] at nd
  obtain ⟨t,mt,xt⟩ := List.mem_flatten.mp (g.vertices.mem_iff.mpr xg)
  have unique {i j k} (a : next i j) (b : next i k) : j = k := by
    obtain ⟨_,v,hv⟩ := a
    obtain ⟨_,w,hw⟩ := b
    exact Route.across_blocks (g.vertices.symm.nodup (darts_nodup _ g.unique)) v w hv hw
  refine ⟨t,mt,Route.cyclic_factor (P:=next) unique (fun _ _ h => ⟨_,mt,h⟩) xt ?_
    (rot.perm.nodup (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1)⟩
  intro i j step
  have jb : j ∈ b := by
    obtain ⟨c,d,he⟩ := step
    cases c <;> simp only [List.nil_append,List.cons_append,List.cons.injEq] at he <;>
      simp [← he.2]
  obtain ⟨m,n,rfl,he⟩ := Outer.split_rotation rot
  rw [he] at step
  exact h.transfer f p u cut aB (Route.along_rotate _ _ _ _ step)
    (fun e => nl (e ▸ jb)) (fun e => nr (e ▸ jb))

end ConvexOrthogonal.Plane
