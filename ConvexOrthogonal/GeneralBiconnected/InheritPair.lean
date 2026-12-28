import ConvexOrthogonal.GeneralBiconnected.Inherits

/-! §4 le:22. Unrestricted S and P₂ cuts with the actual path
and face containing each child word. -/
namespace ConvexOrthogonal.SPQR
variable {E : Type} {P Q : Region E} {u v a b c d : PoleSpec (Dart E)}
    {s : State u v} {i : Item E}

def HasChild (i : Item E) (P : Region E) (u v : PoleSpec (Dart E)) :=
  ∃ x : Item E, ∃ t : State u v, P.items x ∧ x.2.HasState t ∧ Inherits i x

theorem seriesChildren (h : (Region.series P Q a b).items i) (hs : i.2.HasState s) :
    HasChild i P u a ∧ HasChild i Q b v := by
  classical
  obtain ⟨G,p⟩ := i
  change Region.series _ _ _ _ G p.left p.right at h
  obtain ⟨X,Y,z,m,n,cov,rfl,_,l,r⟩ := h
  obtain ⟨x,y,t,w,hx,hy,⟨_,_,_,tw,ts,_⟩,_,sx,sy,xl,xr,yl,yr,_⟩ :=
    z.backward (z:=p) ⟨l,r⟩ cov hs
  have tx : x.kind = p.kind := hx.1.trans (ts.trans hs.1.symm)
  have ty : y.kind = p.kind := hy.1.trans (tw.symm.trans (ts.trans hs.1.symm))
  refine ⟨⟨⟨X,x⟩,t,?_,hx,sx,List.subset_append_left _ _,
    inner_of_subset (G:=X) (H:=z.graph) (List.subset_append_left _ _),?_,?_⟩,
    ⟨⟨Y,y⟩,w,?_,hy,sy,List.subset_append_right _ _,
    inner_of_subset (G:=Y) (H:=z.graph) (List.subset_append_right _ _),?_,?_⟩⟩
  · exact show P X x.left x.right from by rw [xl,xr]; exact m
  · exact .inl ⟨congrArg PairType.left tx,show List.IsInfix x.left.darts p.left.darts from by
      rw [xl,l,Side.linked_darts]; exact List.infix_append_right⟩
  · exact .inr (.inl ⟨congrArg PairType.right tx,show List.IsInfix x.right.darts p.right.darts from by
      rw [xr,r,Side.linked_darts]; exact List.infix_append_left⟩)
  · exact show Q Y y.left y.right from by rw [yl,yr]; exact n
  · exact .inl ⟨congrArg PairType.left ty,show List.IsInfix y.left.darts p.left.darts from by
      rw [yl,l,Side.linked_darts]; exact List.infix_append_left⟩
  · exact .inr (.inl ⟨congrArg PairType.right ty,show List.IsInfix y.right.darts p.right.darts from by
      rw [yr,r,Side.linked_darts]; exact List.infix_append_right⟩)

theorem parallelChildren (h : (Region.parallel P Q a b c d u v).items i) (hs : i.2.HasState s) :
    HasChild i P a b ∧ HasChild i Q c d := by
  classical
  obtain ⟨G,p⟩ := i
  change Region.parallel P Q a b c d u v G p.left p.right at h
  obtain ⟨X,Y,z,m,n,cov,rfl,_,l,r⟩ := h
  obtain ⟨x,y,t,w,hx,hy,⟨_,_,_,_,tx,ix,iy,ty,_⟩,_,xl,xr,yl,yr,sx,sy,_⟩ :=
    z.backward (z:=p) ⟨l,r⟩ cov hs
  have face : z.A.right.darts ++ z.B.left.darts ∈ z.graph.inner := List.mem_cons_self
  refine ⟨⟨⟨X,x⟩,t,?_,hx,sx,List.subset_append_left _ _,
    inner_of_subset (G:=X) (H:=z.graph) (fun _ f => List.mem_cons_of_mem _ (List.mem_append_left _ f)),?_,?_⟩,
    ⟨⟨Y,y⟩,w,?_,hy,sy,List.subset_append_right _ _,
    inner_of_subset (G:=Y) (H:=z.graph) (fun _ f => List.mem_cons_of_mem _ (List.mem_append_right _ f)),?_,?_⟩⟩
  · exact show P X x.left x.right from by rw [xl,xr]; exact m
  · apply Or.inl
    change x.kind.left = p.kind.left ∧ List.IsInfix x.left.darts p.left.darts
    rw [hx.1,hs.1,xl,l]
    exact ⟨tx,List.infix_refl _⟩
  · exact .inr (.inr ⟨(congrArg PairType.right hx.1).trans ix,_,face,_,.refl _,
      show List.IsInfix x.right.darts _ from by rw [xr]; exact List.infix_append_left⟩)
  · exact show Q Y y.left y.right from by rw [yl,yr]; exact n
  · exact .inr (.inr ⟨(congrArg PairType.left hy.1).trans iy,_,face,_,.refl _,
      show List.IsInfix y.left.darts _ from by rw [yl]; exact List.infix_append_right⟩)
  · refine .inr (.inl ?_)
    change y.kind.right = p.kind.right ∧ List.IsInfix y.right.darts p.right.darts
    rw [hy.1,hs.1,yr,r]
    exact ⟨ty,List.infix_refl _⟩

end ConvexOrthogonal.SPQR
