import ConvexOrthogonal.SeriesParallel.CoverageRegular

/-! §4.4. Every marked component of a plan cuts at two distinct
pole vertices. The construction below does not use a partial assignment
or assume that it has a state. -/
namespace ConvexOrthogonal
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)} {l r : Side E}

private theorem swap_middle {D : Type} (a b c d : List D) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a)

theorem Series.Cut.partitions (c : Series.Cut G H) (nd : (G.edges ++ H.edges).Nodup) :
    c.graph.Partitions := by
  refine ⟨nd,?_,?_⟩
  · have h := (swap_middle c.A.darts c.B.darts c.A.others.flatten c.B.others.flatten).trans
      (c.A.vertices.append c.B.vertices)
    simpa only [Series.Cut.graph,List.flatten_cons,List.flatten_append,Plane.darts,
      List.flatMap_append] using h
  · have h := (swap_middle c.A.right.darts (c.B.right.darts ++ c.B.left.darts)
      (c.A.left.darts ++ G.inner.flatten) H.inner.flatten).trans (by
        simpa only [List.flatten_cons,c.A.cut,c.B.cut,List.append_assoc] using
          c.A.partition.walks.append c.B.partition.walks)
    simpa only [Series.Cut.graph,List.flatten_cons,List.flatten_append,Plane.darts,
      List.flatMap_append,Side.linked_darts,List.append_assoc] using h

theorem Parallel.Cut.partitions (c : Parallel.Cut G H) (nd : (G.edges ++ H.edges).Nodup) :
    c.graph.Partitions := by
  refine ⟨nd,?_,?_⟩
  · have hu : ((c.B.U.darts ++ c.A.U.darts) ++ (c.A.V.darts ++ c.B.V.darts)).Perm
        ((c.A.U.darts ++ c.A.V.darts) ++ (c.B.U.darts ++ c.B.V.darts)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := c.B.U.darts)
          (l₂ := c.A.U.darts ++ c.A.V.darts)).append_right c.B.V.darts
    have h := (hu.append_right (c.A.others.flatten ++ c.B.others.flatten)).trans
      ((swap_middle _ _ _ _).trans (c.A.vertices.append c.B.vertices))
    simpa only [Parallel.Cut.graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h
  · have ht : (c.B.right.darts ++ (c.A.left.darts ++ c.A.right.darts)).Perm
        ((c.A.right.darts ++ c.A.left.darts) ++ c.B.right.darts) :=
      List.perm_append_comm.trans (List.perm_append_comm.append_right _)
    have hm : ((c.B.right.darts ++ c.A.left.darts) ++
        (c.A.right.darts ++ c.B.left.darts)).Perm
        ((c.A.right.darts ++ c.A.left.darts) ++ (c.B.right.darts ++ c.B.left.darts)) := by
      simpa only [List.append_assoc] using ht.append_right c.B.left.darts
    have h := (hm.append_right (G.inner.flatten ++ H.inner.flatten)).trans
      ((swap_middle _ _ _ _).trans (by
        simpa only [List.flatten_cons,c.A.U.cut,c.B.U.cut,c.A.leftU,c.A.rightU,
          c.B.leftU,c.B.rightU] using c.A.U.partition.walks.append c.B.U.partition.walks))
    simpa only [Parallel.Cut.graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h

theorem Plan.outer (t : Plan E u v) (h : t.region G l r) :
    G.outer = r.darts ++ l.darts := by
  cases t with
  | edge => obtain ⟨rfl,rfl,rfl⟩ := h; rfl
  | series => obtain ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ := h; rfl
  | both =>
    rcases h with ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ <;> rfl
  | six =>
    rcases h with ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ |
      ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ |
      ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ <;> rfl

theorem Plan.partitions (t : Plan E u v) (nd : t.edges.Nodup) (h : t.region G l r) :
    G.Partitions := by
  have he := (t.tracks _ _ _ h).1.symm.nodup nd
  cases t with
  | edge d => obtain ⟨rfl,_,_⟩ := h; exact Q.partitions d
  | series => obtain ⟨_,_,c,_,_,_,rfl,_⟩ := h; exact c.partitions he
  | both =>
    rcases h with ⟨_,_,c,_,_,_,rfl,_⟩ | ⟨_,_,c,_,_,_,rfl,_⟩ <;> exact c.partitions he
  | six =>
    rcases h with ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ <;> exact c.second.partitions he

theorem Plane.branch_exists (hp : G.Partitions)
    (he : G.vertices.length + G.inner.length = G.edges.length + 1)
    (cut : G.outer = r.darts ++ l.darts) (reg : G.RegularBoundary l r) :
    ∃ c : Parallel.Branch G, c.left = l ∧ c.right = r := by
  have row {d} (hm : d ∈ r.darts ++ l.darts) : ∃ w ∈ G.vertices, d ∈ w :=
    List.mem_flatten.mp (hp.vertices.mem_iff.mpr (hp.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,by rwa [cut]⟩)))
  obtain ⟨a,ha,ia⟩ := row (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨b,hb,ib⟩ := row (List.mem_append_right _ List.mem_cons_self)
  have diff : b ≠ a := by
    rintro rfl
    have nd := hp.outer_nodup
    rw [cut] at nd
    exact (List.nodup_append.mp nd).2.2 _ List.mem_cons_self _ List.mem_cons_self
      (reg.left _ ha _ ia _ ib List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp ha
  have p : G.vertices.Perm (a :: (s ++ t)) := by rw [eq]; exact List.perm_middle
  obtain ⟨m,n,q⟩ := List.mem_iff_append.mp ((List.mem_cons.mp (p.mem_iff.mp hb)).resolve_left diff)
  have split : G.vertices.Perm (a :: b :: (m ++ n)) := p.trans (.cons _ (by rw [q]; exact List.perm_middle))
  obtain ⟨u,i,rfl⟩ := List.mem_iff_append.mp ia
  obtain ⟨v,j,rfl⟩ := List.mem_iff_append.mp ib
  let A : Series.Branch G := ⟨l,r,r.start,i ++ u,u,r.start :: i,(v ++ l.start :: j) :: (m ++ n),
    rfl,split,.inr rfl,cut,hp,he⟩
  let B : Series.Branch G := ⟨l,r,l.start,j ++ v,v,l.start :: j,(u ++ r.start :: i) :: (m ++ n),
    rfl,split.trans (.swap _ _ _),.inl rfl,cut,hp,he⟩
  exact ⟨⟨l,r,A,B,rfl,rfl,rfl,rfl,rfl,rfl,m ++ n,.refl _⟩,rfl,rfl⟩

theorem Plan.branch (t : Plan E u v) (nd : t.edges.Nodup) (h : t.region G l r) :
    ∃ c : Parallel.Branch G, c.left = l ∧ c.right = r :=
  Plane.branch_exists (t.partitions nd h) (t.euler h) (t.outer h) (t.regular nd _ _ _ h)

theorem Series.Branch.inside (a : Series.Branch G) (h : PartialShape.AtPole G a.d u) :
    a.darts.Perm u.inside := by
  obtain ⟨_,⟨hd,p,q,hv,rfl⟩,perm⟩ := h
  have hd' : a.d ∈ p ++ q := List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? hd)
  rcases List.mem_cons.mp (a.split.mem_iff.mp hv) with e | e
  · have eq : a.darts.Perm (p ++ q) := by
      rw [Series.Branch.darts,← a.block,e]
      exact List.perm_append_comm
    exact eq.trans (List.perm_append_comm.trans perm)
  exact (a.other_fact e hd' rfl).elim

theorem Parallel.Branch.insideU (c : Parallel.Branch G)
    (h : PartialShape.AtPole G c.right.start u) : c.U.darts.Perm u.inside :=
  c.U.inside (by rw [c.startU]; exact h)

theorem Parallel.Branch.insideV (c : Parallel.Branch G)
    (h : PartialShape.AtPole G c.left.start v) : c.V.darts.Perm v.inside :=
  c.V.inside (by rw [c.startV]; exact h)

end ConvexOrthogonal
