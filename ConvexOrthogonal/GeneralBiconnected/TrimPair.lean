import ConvexOrthogonal.GeneralBiconnected.TrimBranch

/-! §4 le:22. A child can be cut out even if some external dart
could not be inserted at the parent's poles with the given angles. -/
namespace ConvexOrthogonal.SPQR
open Oracle Parallel
variable {E : Type} {P Q : Region E} {u v a b c d : PoleSpec (Dart E)}
    {i : Item E}

def Extracts (i : Item E) (P : Region E) : Prop :=
  ∃ x : Item E, P.items x ∧ Inherits i x

theorem extractBranch {G : Plane E} (p : Item E) (B : Branch G) (k : PairType)
    (mem : P G B.left B.right)
    (e : G.edges ⊆ p.1.edges) (m : B.others ⊆ p.1.vertices) (f : G.inner ⊆ p.1.inner)
    (u : Branch.InRow p.1 B.U) (v : Branch.InRow p.1 B.V)
    (l : Occurs p B.left k.left) (r : Occurs p B.right k.right) :
    Extracts p P := by
  classical
  have ins : B.Inside p.2 k :=
    ⟨e,m,f,l.measured.1,r.measured.1,l.measured.2,r.measured.2⟩
  exact ⟨⟨G,Branch.trim ins u v⟩,mem,rfl,e,inner_of_subset f,segment_of_occurs l,
    segment_of_occurs r⟩

theorem extractSeries (h : (Region.series P Q a b).items i) :
    Extracts i P ∧ Extracts i Q := by
  classical
  obtain ⟨G,p⟩ := i
  change Region.series _ _ _ _ G p.left p.right at h
  obtain ⟨X,Y,z,m,n,cov,rfl,_,l,r⟩ := h
  have sides : z.Sides p := ⟨l,r⟩
  obtain ⟨_,_,_,_,ia,ib,_⟩ := sides.records cov
  let x := Series.Branch.restrict sides.insideA ia
  let y := Series.Branch.restrict sides.insideB ib
  refine ⟨⟨⟨X,x⟩,m,rfl,List.subset_append_left _ _,
    inner_of_subset (G:=X) (H:=z.graph) (List.subset_append_left _ _),?_,?_⟩,
    ⟨⟨Y,y⟩,n,rfl,List.subset_append_right _ _,
    inner_of_subset (G:=Y) (H:=z.graph) (List.subset_append_right _ _),?_,?_⟩⟩
  · exact .inl ⟨rfl,show List.IsInfix z.A.left.darts p.left.darts from by
      rw [l,Side.linked_darts]; exact List.infix_append_right⟩
  · exact .inr (.inl ⟨rfl,show List.IsInfix z.A.right.darts p.right.darts from by
      rw [r,Side.linked_darts]; exact List.infix_append_left⟩)
  · exact .inl ⟨rfl,show List.IsInfix z.B.left.darts p.left.darts from by
      rw [l,Side.linked_darts]; exact List.infix_append_left⟩
  · exact .inr (.inl ⟨rfl,show List.IsInfix z.B.right.darts p.right.darts from by
      rw [r,Side.linked_darts]; exact List.infix_append_right⟩)

theorem extractParallel (h : (Region.parallel P Q a b c d u v).items i) :
    Extracts i P ∧ Extracts i Q := by
  obtain ⟨G,p⟩ := i
  change Region.parallel P Q a b c d u v G p.left p.right at h
  obtain ⟨X,Y,z,m,n,_,rfl,_,l,r⟩ := h
  have face : z.A.right.darts ++ z.B.left.darts ∈ z.graph.inner := List.mem_cons_self
  have U : z.B.U.darts ++ z.A.U.darts ∈ z.graph.vertices := List.mem_cons_self
  have V : z.A.V.darts ++ z.B.V.darts ∈ z.graph.vertices :=
    List.mem_cons_of_mem _ List.mem_cons_self
  constructor
  · refine extractBranch ⟨_,p⟩ z.A (firstKind p.kind) m (List.subset_append_left _ _)
      (fun _ f => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ f)))
      (fun _ f => List.mem_cons_of_mem _ (List.mem_append_left _ f))
      ⟨_,U,List.subset_append_right _ _⟩ ⟨_,V,List.subset_append_left _ _⟩
      (.inl ⟨first_left _,?_⟩)
      (.inr (.inr ⟨first_right _,_,face,List.infix_append_left⟩))
    exact show List.IsInfix _ p.left.darts from by rw [l]
  · refine extractBranch ⟨_,p⟩ z.B (secondKind p.kind) n (List.subset_append_right _ _)
      (fun _ f => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ f)))
      (fun _ f => List.mem_cons_of_mem _ (List.mem_append_right _ f))
      ⟨_,U,List.subset_append_left _ _⟩ ⟨_,V,List.subset_append_right _ _⟩
      (.inr (.inr ⟨second_left _,_,face,List.infix_append_right⟩))
      (.inr (.inl ⟨second_right _,?_⟩))
    exact show List.IsInfix _ p.right.darts from by rw [r]

end ConvexOrthogonal.SPQR
