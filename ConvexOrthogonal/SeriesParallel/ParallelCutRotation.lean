import ConvexOrthogonal.SeriesParallel.CutRotation
import ConvexOrthogonal.SeriesParallel.ParallelCut

/-! §4.3, le:25. The two cuts of a parallel join change four
face-successor steps. Each of these changes is forced by concatenating
the two vertex blocks. This argument uses no shape assignments. -/

namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H K : Plane E} {x y : Dart E} {l : List (Dart E)}

namespace Branch
variable {a : Branch G}

private structure Blocks (a : Branch G) (K : Plane E) : Prop where
  others : a.others ⊆ K.vertices
  U : a.U.Retained K
  V : a.V.Retained K

private theorem outer (a : Branch G) : G.outer = a.right.darts ++ a.left.darts := by
  rw [a.U.cut,a.rightU,a.leftU]

private theorem carry (h : Blocks a K) (step : G.Successor x y)
    (hy : y ∈ a.right.rest ++ (a.left.rest ++ G.inner.flatten)) : K.Successor x y := by
  obtain ⟨w,hw,hn⟩ := step
  rcases List.mem_cons.mp (a.U.split.mem_iff.mp hw) with rfl | other
  · exact h.U.extend hn (a.U.unchanged (by rwa [a.rightU,a.leftU]))
  rcases List.mem_cons.mp (a.split.mem_iff.mp other) with rfl | rest
  · exact h.V.extend hn (a.V.unchanged (by rwa [a.rightV,a.leftV]))
  exact ⟨_,h.others rest,hn⟩

private theorem carry_inner (h : Blocks a K) (hf : G.FollowsRotation)
    (hl : l ∈ G.inner) (step : CyclicNext l x y) : K.Successor x y :=
  carry h (hf l (List.mem_cons_of_mem _ hl) x y step)
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨_,hl,step.mem_target⟩)))

private theorem along (h : Blocks a K) (hf : G.FollowsRotation)
    {m : Side E} (hm : m = a.left ∨ m = a.right)
    (hs : List.IsInfix [x,y] m.darts) : K.Successor x y := by
  have he : y ∈ m.rest := by
    obtain ⟨i,j,e⟩ := hs
    cases i <;> simp only [Side.darts,List.nil_append,List.cons_append,List.cons.injEq] at e <;>
      simp [← e.2]
  apply carry h
  · apply hf G.outer List.mem_cons_self
    rw [a.outer]
    apply CyclicNext.of_pair
    rcases hm with rfl | rfl
    · exact hs.trans List.infix_append_right
    · exact hs.trans List.infix_append_left
  · rcases hm with rfl | rfl <;> simp [he]

private theorem intoU (a : Branch G) (hf : G.FollowsRotation)
    (last : a.left.darts.getLast? = some x) : G.Successor x a.U.d := by
  apply hf G.outer List.mem_cons_self
  rw [a.outer,a.startU]
  exact CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl

private theorem intoV (a : Branch G) (hf : G.FollowsRotation)
    (last : a.right.darts.getLast? = some x) : G.Successor x a.V.d := by
  apply hf G.outer List.mem_cons_self
  rw [a.outer,a.startV]
  apply CyclicNext.rotate
  exact CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl

end Branch

theorem Cut.follows (c : Cut G H) (ha : G.FollowsRotation) (hb : H.FollowsRotation) :
    c.graph.FollowsRotation := by
  have u : c.B.U.darts ++ c.A.U.darts ∈ c.graph.vertices := List.mem_cons_self
  have v : c.A.V.darts ++ c.B.V.darts ∈ c.graph.vertices :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have ka : Branch.Blocks c.A c.graph := ⟨fun _ h => by simp [Cut.graph,h],
    ⟨_,u,List.infix_append_right⟩,⟨_,v,List.infix_append_left⟩⟩
  have kb : Branch.Blocks c.B c.graph := ⟨fun _ h => by simp [Cut.graph,h],
    ⟨_,u,List.infix_append_left⟩,⟨_,v,List.infix_append_right⟩⟩
  have au : c.A.right.darts.head? = some c.A.U.d := by rw [c.A.startU]; rfl
  have bu : c.B.right.darts.head? = some c.B.U.d := by rw [c.B.startU]; rfl
  have av : c.A.left.darts.head? = some c.A.V.d := by rw [c.A.startV]; rfl
  have bv : c.B.left.darts.head? = some c.B.V.d := by rw [c.B.startV]; rfl
  intro l hl x y step
  rcases List.mem_cons.mp hl with rfl | hm
  · change CyclicNext (c.B.right.darts ++ c.A.left.darts) x y at step
    rcases step.append_cases bu av with ib | ia | ⟨last,rfl⟩ | ⟨last,rfl⟩
    · exact Branch.along kb hb (.inr rfl) ib
    · exact Branch.along ka ha (.inl rfl) ia
    · exact c.B.V.cross_to c.A.V (c.B.intoV hb last) (.inr v)
    · exact c.A.U.cross_to c.B.U (c.A.intoU ha last) (.inr u)
  rcases List.mem_cons.mp hm with rfl | other
  · rcases step.append_cases au bv with ia | ib | ⟨last,rfl⟩ | ⟨last,rfl⟩
    · exact Branch.along ka ha (.inr rfl) ia
    · exact Branch.along kb hb (.inl rfl) ib
    · exact c.A.V.cross_to c.B.V (c.A.intoV ha last) (.inl v)
    · exact c.B.U.cross_to c.A.U (c.B.intoU hb last) (.inl u)
  rcases List.mem_append.mp other with hv | hv
  · exact Branch.carry_inner ka ha hv step
  · exact Branch.carry_inner kb hb hv step

end ConvexOrthogonal.Parallel
