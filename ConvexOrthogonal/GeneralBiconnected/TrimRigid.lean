import ConvexOrthogonal.GeneralBiconnected.TrimPair
import ConvexOrthogonal.GeneralBiconnected.InheritRigid

/-! §4 le:22. Angular complement on an arbitrary rigid expansion. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
    {R : RStep D d J} {X : Parts J E} {F : Wire D → Region E}

theorem inRow (R : RStep D d J) (X : Parts J E) (x : J × Bank) :
    Parallel.Branch.InRow (R.expand X).graph ((R.expand X).branchAt x) := by
  have here : x ∈ R.order.rotations.flatten := by
    apply R.planar.vertices.mem_iff.mpr
    refine List.mem_flatMap.mpr ⟨x.1,R.order.all _,?_⟩
    rcases x with ⟨j,_|_⟩ <;> simp
  obtain ⟨xs,m,e⟩ := List.mem_flatten.mp here
  refine ⟨xs.flatMap (R.expand X).block,
    List.mem_append_left _ (List.mem_map_of_mem m),?_⟩
  exact fun _ h => List.mem_flatMap.mpr ⟨x,e,h⟩

theorem extract {i : Item E} {j : Direction D.tree}
    (parent : (R.region F).items i) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ Extracts i (F w) := by
  classical
  obtain ⟨G,p⟩ := i
  change R.region F G p.left p.right at parent
  obtain ⟨X,mem,rfl,hl,hr⟩ := parent
  obtain ⟨a,e⟩ := R.all j child
  refine ⟨R.wire a,e,extractBranch ⟨_,p⟩ (X.item a).2 (R.role p.kind a) (mem a) ?_ ?_ ?_
    (R.inRow X (a,.right)) (R.inRow X (a,.left))
    (occurs p hl hr (a,.left)) (occurs p hl hr (a,.right))⟩
  · exact fun _ h => List.mem_flatMap.mpr ⟨a,R.order.all a,h⟩
  · exact fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,R.order.all a,h⟩)
  · exact fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,R.order.all a,h⟩)

end ConvexOrthogonal.SPQR.RStep
