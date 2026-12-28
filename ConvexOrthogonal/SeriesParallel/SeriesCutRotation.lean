import ConvexOrthogonal.SeriesParallel.CutRotation
import ConvexOrthogonal.SeriesParallel.SeriesInverse

/-! §4.2, le:24. Series composition of two incidence systems preserves
their face-successor rule, even if neither has any admissible shape. -/

namespace ConvexOrthogonal.Series
variable {E : Type} {G H K : Plane E} {x y : Dart E} {l : List (Dart E)}

namespace Branch
variable {a : Branch G}

private theorem carry (h : a.Retained K) (keep : a.others ⊆ K.vertices)
    (step : G.Successor x y) (hne : y ≠ a.d) : K.Successor x y := by
  obtain ⟨w,hw,hn⟩ := step
  rcases List.mem_cons.mp (a.split.mem_iff.mp hw) with rfl | other
  · exact h.extend hn hne
  · exact ⟨_,keep other,hn⟩

private theorem carry_inner (h : a.Retained K) (keep : a.others ⊆ K.vertices)
    (hf : G.FollowsRotation) (hl : l ∈ G.inner) (step : CyclicNext l x y) :
    K.Successor x y :=
  carry h keep (hf l (List.mem_cons_of_mem _ hl) x y step)
    (a.unchanged (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨_,hl,step.mem_target⟩))))

private theorem along (h : a.Retained K) (keep : a.others ⊆ K.vertices)
    (head : l.head? = some a.d) (hn : l.Nodup)
    (hf : ∀ {i j}, CyclicNext l i j → G.Successor i j)
    (lin : List.IsInfix [x,y] l) : K.Successor x y := by
  apply carry h keep (hf (CyclicNext.of_pair lin))
  obtain ⟨m,n,rfl⟩ := lin
  rw [List.append_assoc,List.nodup_append] at hn
  cases m with
  | nil =>
    have : x = a.d := Option.some.inj head
    exact fun eq => (List.nodup_cons.mp hn.2.1).1 (by simp [this,eq])
  | cons u m =>
    have : u = a.d := Option.some.inj head
    exact fun eq => hn.2.2 u (by simp) y (by simp) (this.trans eq.symm)

end Branch

theorem Cut.follows (c : Cut G H) (ha : G.FollowsRotation) (hb : H.FollowsRotation) :
    c.graph.FollowsRotation := by
  have join : c.A.darts ++ c.B.darts ∈ c.graph.vertices := List.mem_cons_self
  have ka : c.A.Retained c.graph := ⟨_,join,List.infix_append_left⟩
  have kb : c.B.Retained c.graph := ⟨_,join,List.infix_append_right⟩
  have keepA : c.A.others ⊆ c.graph.vertices :=
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have keepB : c.B.others ⊆ c.graph.vertices :=
    fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  intro v hmem x y step
  rcases List.mem_cons.mp hmem with rfl | inside
  · let A := c.A.left.darts ++ c.A.right.darts
    let B := c.B.right.darts ++ c.B.left.darts
    have sa : A.head? = some c.A.d := by rw [c.left]; rfl
    have sb : B.head? = some c.B.d := by rw [c.right]; rfl
    have na : A.Nodup := List.perm_append_comm.nodup
      (c.A.cut ▸ c.A.partition.outer_nodup : (c.A.right.darts ++ c.A.left.darts).Nodup)
    have nb : B.Nodup := by unfold B; rw [← c.B.cut]; exact c.B.partition.outer_nodup
    have fa {u v} (h : CyclicNext A u v) : G.Successor u v := by
      apply ha G.outer List.mem_cons_self
      rw [c.A.cut]
      exact h.rotate
    have fb {u v} (h : CyclicNext B u v) : H.Successor u v := by
      apply hb H.outer List.mem_cons_self
      rw [c.B.cut]
      exact h
    have hs : CyclicNext (A ++ B) x y := by
      have h : CyclicNext ((c.A.right.darts ++ B) ++ c.A.left.darts) x y := by
        simpa only [Cut.graph,Side.linked_darts,B,List.append_assoc] using step
      simpa only [A,List.append_assoc] using h.rotate
    rcases hs.append_cases sa sb with ia | ib | ⟨last,rfl⟩ | ⟨last,rfl⟩
    · exact Branch.along ka keepA sa na fa ia
    · exact Branch.along kb keepB sb nb fb ib
    · exact c.A.cross_to c.B (fa (CyclicNext.wrap last sa)) (.inl join)
    · exact c.B.cross_to c.A (fb (CyclicNext.wrap last sb)) (.inr join)
  rcases List.mem_append.mp inside with hv | hv
  · exact Branch.carry_inner ka keepA ha hv step
  · exact Branch.carry_inner kb keepB hb hv step

end ConvexOrthogonal.Series
