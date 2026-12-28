import ConvexOrthogonal.GeneralBiconnected.InheritPair

/-! §4 le:22. The middle child of a P₃ expansion inherits one
word from each of the two new inner faces. -/
namespace ConvexOrthogonal.SPQR
variable {E : Type} {P Q R : Region E} {u v a b c d e f : PoleSpec (Dart E)}
    {s : State u v} {i : Item E}

theorem tripleChildren (h : (Region.triple P Q R a b c d e f u v).items i)
    (hs : i.2.HasState s) :
    HasChild i P a b ∧ HasChild i Q c d ∧ HasChild i R e f := by
  classical
  obtain ⟨G,p⟩ := i
  change Region.triple P Q R a b c d e f u v G p.left p.right at h
  obtain ⟨X,Y,Z,k,m,n,o,cov,rfl,_,l,r⟩ := h
  obtain ⟨x,y,z,t,w,g,hx,hy,hz,⟨_,_,tx,ix,iy,iz,tz,_⟩,_,sx,sy,sz,xl,xr,yl,yr,zl,zr,_⟩ :=
    k.backward (t:=p) ⟨l,r⟩ cov hs
  have one : k.X.right.darts ++ k.Y.left.darts ∈ k.graph.inner :=
    List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have two : k.Y.right.darts ++ k.Z.left.darts ∈ k.graph.inner := List.mem_cons_self
  have middle := hy.1.trans iy
  refine ⟨⟨⟨X,x⟩,t,?_,hx,sx,List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _),
    inner_of_subset (G:=X) (H:=k.graph) (fun _ f => List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ f)))),?_,?_⟩,
    ⟨⟨Y,y⟩,w,?_,hy,sy,List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _),
    inner_of_subset (G:=Y) (H:=k.graph) (fun _ f => List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ f)))),?_,?_⟩,
    ⟨⟨Z,z⟩,g,?_,hz,sz,List.subset_append_right _ _,
    inner_of_subset (G:=Z) (H:=k.graph) (fun _ f => List.mem_cons_of_mem _
      (List.mem_append_right _ f)),?_,?_⟩⟩
  · exact show P X x.left x.right from by rw [xl,xr]; exact m
  · apply Or.inl
    change x.kind.left = p.kind.left ∧ List.IsInfix x.left.darts p.left.darts
    rw [hx.1,hs.1,xl,l]
    exact ⟨tx,List.infix_refl _⟩
  · exact .inr (.inr ⟨(congrArg PairType.right hx.1).trans ix,_,one,_,.refl _,
      show List.IsInfix x.right.darts _ from by rw [xr]; exact List.infix_append_left⟩)
  · exact show Q Y y.left y.right from by rw [yl,yr]; exact n
  · exact .inr (.inr ⟨congrArg PairType.left middle,_,one,_,.refl _,
      show List.IsInfix y.left.darts _ from by rw [yl]; exact List.infix_append_right⟩)
  · exact .inr (.inr ⟨congrArg PairType.right middle,_,two,_,.refl _,
      show List.IsInfix y.right.darts _ from by rw [yr]; exact List.infix_append_left⟩)
  · exact show R Z z.left z.right from by rw [zl,zr]; exact o
  · exact .inr (.inr ⟨(congrArg PairType.left hz.1).trans iz,_,two,_,.refl _,
      show List.IsInfix z.left.darts _ from by rw [zl]; exact List.infix_append_right⟩)
  · refine .inr (.inl ?_)
    change z.kind.right = p.kind.right ∧ List.IsInfix z.right.darts p.right.darts
    rw [hz.1,hs.1,zr,r]
    exact ⟨tz,List.infix_refl _⟩

theorem bothChildren (h : (Region.both P Q a b c d u v).items i)
    (hs : i.2.HasState s) : HasChild i P a b ∧ HasChild i Q c d := by
  rcases h with h | h
  · exact parallelChildren h hs
  exact (parallelChildren h hs).symm

theorem sixChildren (h : (Region.six P Q R a b c d e f u v).items i)
    (hs : i.2.HasState s) :
    HasChild i P a b ∧ HasChild i Q c d ∧ HasChild i R e f := by
  rcases h with h | h | h | h | h | h
  · exact tripleChildren h hs
  · obtain ⟨x,z,y⟩ := tripleChildren h hs
    exact ⟨x,y,z⟩
  · obtain ⟨y,x,z⟩ := tripleChildren h hs
    exact ⟨x,y,z⟩
  · obtain ⟨y,z,x⟩ := tripleChildren h hs
    exact ⟨x,y,z⟩
  · obtain ⟨z,x,y⟩ := tripleChildren h hs
    exact ⟨x,y,z⟩
  · obtain ⟨z,y,x⟩ := tripleChildren h hs
    exact ⟨x,y,z⟩

end ConvexOrthogonal.SPQR
