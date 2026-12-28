import ConvexOrthogonal.GeneralBiconnected.TrimPair

/-! §4 le:22. Unrestricted extraction for all six possible orders. -/
namespace ConvexOrthogonal.SPQR
open Parallel
variable {E : Type} {P Q R : Region E} {u v a b c d e f : PoleSpec (Dart E)}
    {i : Item E}

theorem extractTriple (h : (Region.triple P Q R a b c d e f u v).items i) :
    Extracts i P ∧ Extracts i Q ∧ Extracts i R := by
  obtain ⟨G,p⟩ := i
  change Region.triple P Q R a b c d e f u v G p.left p.right at h
  obtain ⟨X,Y,Z,k,m,n,o,_,rfl,_,l,r⟩ := h
  have one : k.X.right.darts ++ k.Y.left.darts ∈ k.graph.inner :=
    List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have two : k.Y.right.darts ++ k.Z.left.darts ∈ k.graph.inner := List.mem_cons_self
  have U : k.Z.U.darts ++ (k.Y.U.darts ++ k.X.U.darts) ∈ k.graph.vertices := List.mem_cons_self
  have V : (k.X.V.darts ++ k.Y.V.darts) ++ k.Z.V.darts ∈ k.graph.vertices :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨?_,?_,?_⟩
  · refine extractBranch ⟨_,p⟩ k.X (firstKind p.kind) m
      (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _))
      (fun _ f => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ f))))
      (fun _ f => List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ f))))
      ⟨_,U,fun _ h => List.mem_append_right _ (List.mem_append_right _ h)⟩
      ⟨_,V,fun _ h => List.mem_append_left _ (List.mem_append_left _ h)⟩
      (.inl ⟨first_left _,?_⟩)
      (.inr (.inr ⟨first_right _,_,one,List.infix_append_left⟩))
    exact show List.IsInfix _ p.left.darts from by rw [l]
  · exact extractBranch ⟨_,p⟩ k.Y .II n
      (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _))
      (fun _ f => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ f))))
      (fun _ f => List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ f))))
      ⟨_,U,fun _ h => List.mem_append_right _ (List.mem_append_left _ h)⟩
      ⟨_,V,fun _ h => List.mem_append_left _ (List.mem_append_right _ h)⟩
      (.inr (.inr ⟨rfl,_,one,List.infix_append_right⟩))
      (.inr (.inr ⟨rfl,_,two,List.infix_append_left⟩))
  · refine extractBranch ⟨_,p⟩ k.Z (secondKind p.kind) o (List.subset_append_right _ _)
      (fun _ f => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ f)))
      (fun _ f => List.mem_cons_of_mem _ (List.mem_append_right _ f))
      ⟨_,U,List.subset_append_left _ _⟩ ⟨_,V,List.subset_append_right _ _⟩
      (.inr (.inr ⟨second_left _,_,two,List.infix_append_right⟩))
      (.inr (.inl ⟨second_right _,?_⟩))
    exact show List.IsInfix _ p.right.darts from by rw [r]

theorem extractBoth (h : (Region.both P Q a b c d u v).items i) : Extracts i P ∧ Extracts i Q := by
  rcases h with h | h
  · exact extractParallel h
  exact (extractParallel h).symm

theorem extractSix (h : (Region.six P Q R a b c d e f u v).items i) :
    Extracts i P ∧ Extracts i Q ∧ Extracts i R := by
  rcases h with h | h | h | h | h | h
  · exact extractTriple h
  · obtain ⟨x,z,y⟩ := extractTriple h
    exact ⟨x,y,z⟩
  · obtain ⟨y,x,z⟩ := extractTriple h
    exact ⟨x,y,z⟩
  · obtain ⟨y,z,x⟩ := extractTriple h
    exact ⟨x,y,z⟩
  · obtain ⟨z,x,y⟩ := extractTriple h
    exact ⟨x,y,z⟩
  · obtain ⟨z,y,x⟩ := extractTriple h
    exact ⟨x,y,z⟩

end ConvexOrthogonal.SPQR
