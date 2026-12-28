import ConvexOrthogonal.SeriesParallel.SeriesBranch
import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-! §4.2–4.3. Successors for joins of incidence lists. These statements
do not involve partial representations, port records, or costs. In a
concatenation of two nonempty walks there are exactly two places where a
cyclic successor can change. No distinctness assumption on the new walk
is needed for this decomposition. -/

namespace ConvexOrthogonal
namespace CyclicNext
variable {D : Type} {a b : List D} {x y d e : D}

theorem of_pair (h : List.IsInfix [x,y] a) : CyclicNext a x y := by
  obtain ⟨m,n,rfl⟩ := h
  exact ⟨m,y::n,by simp,rfl⟩

theorem mem_target (h : CyclicNext a x y) : y ∈ a := by
  obtain ⟨m,n,hm,_⟩ := h.reverse
  rw [← List.mem_reverse,hm]
  simp

theorem pair_of_ne_head (h : CyclicNext a x y) (hd : a.head? = some d) (hne : y ≠ d) :
    List.IsInfix [x,y] a := by
  obtain ⟨s,t,rfl,ht⟩ := h
  cases t with
  | nil => exact False.elim (hne (Option.some.inj (ht.symm.trans hd)))
  | cons z zs =>
    have := Option.some.inj ht
    subst z
    exact ⟨s,zs,by simp⟩

theorem append_cases (h : CyclicNext (a ++ b) x y)
    (hd : a.head? = some d) (he : b.head? = some e) :
    List.IsInfix [x,y] a ∨ List.IsInfix [x,y] b ∨
    (a.getLast? = some x ∧ y = e) ∨ (b.getLast? = some x ∧ y = d) := by
  obtain ⟨m,n,hm,hn⟩ := h
  rcases List.append_eq_append_iff.mp hm with ⟨z,rfl,rfl⟩ | ⟨z,rfl,hz⟩
  · cases n with
    | nil =>
      simp only [List.nil_append,List.append_assoc,List.head?_append,hd,Option.some_or] at hn
      exact .inr (.inr (.inr ⟨by simp, (Option.some.inj hn).symm⟩))
    | cons u n =>
      have := Option.some.inj hn
      subst u
      exact .inr (.inl ⟨z,n,by simp⟩)
  cases z with
  | nil =>
    rw [List.nil_append] at hz
    subst b
    cases n with
    | nil =>
      rw [List.append_nil] at hd
      simp only [List.nil_append,List.head?_append,hd,Option.some_or] at hn
      exact .inr (.inr (.inr ⟨rfl,(Option.some.inj hn).symm⟩))
    | cons u n =>
      have := Option.some.inj hn
      subst u
      exact .inr (.inl ⟨[],n,rfl⟩)
  | cons u z =>
    rw [List.cons_append, List.cons.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    cases z with
    | nil =>
      simp only [List.nil_append,List.append_assoc,List.head?_append,he,Option.some_or] at hn
      exact .inr (.inr (.inl ⟨by simp,(Option.some.inj hn).symm⟩))
    | cons v z =>
      have := Option.some.inj hn
      subst v
      exact .inl ⟨m,z,by simp⟩

theorem change_wrap (h : CyclicNext a x d) (hd : a.head? = some d) (hn : a.Nodup)
    (he : b.head? = some e) : CyclicNext (a ++ b) x e := by
  have ne : a ≠ [] := by rintro rfl; contradiction
  have last := List.getLast?_eq_some_getLast ne
  have eq := Route.next_unique ((List.reverse_perm _).symm.nodup hn)
    (wrap last hd).reverse h.reverse
  apply CyclicNext.rotate
  exact wrap (by rw [List.getLast?_append,last,Option.some_or,eq])
    (by rw [List.head?_append,he,Option.some_or])

end CyclicNext

namespace Series.Branch
variable {E : Type} {G H K : Plane E} {x y : Dart E}

def Retained (a : Branch G) (K : Plane E) :=
  ∃ w ∈ K.vertices, List.IsInfix a.darts w

theorem Retained.extend {a : Branch G} (h : a.Retained K)
    (step : CyclicNext (a.before ++ a.after) x.twin y) (hne : y ≠ a.d) :
    K.Successor x y := by
  obtain ⟨w,hw,hi⟩ := h
  have step' : CyclicNext a.darts x.twin y := by
    rw [darts,← a.block]
    exact step.rotate
  exact ⟨_,hw,CyclicNext.of_pair ((step'.pair_of_ne_head rfl hne).trans hi)⟩

theorem cross_to (a : Branch G) (b : Branch H) (h : G.Successor x a.d)
    (join : a.darts ++ b.darts ∈ K.vertices ∨ b.darts ++ a.darts ∈ K.vertices) :
    K.Successor x b.d := by
  have step : CyclicNext a.darts x.twin a.d := by
    obtain ⟨w,hw,hs⟩ := h
    rcases List.mem_cons.mp (a.split.mem_iff.mp hw) with rfl | other
    · rw [darts,← a.block]
      exact hs.rotate
    · exact False.elim (a.other_fact other hs.mem_target rfl)
  have link : CyclicNext (a.darts ++ b.darts) x.twin b.d :=
    step.change_wrap rfl (List.nodup_append.mp a.nodup).1 rfl
  rcases join with hj | hj
  · exact ⟨_,hj,link⟩
  · exact ⟨_,hj,link.rotate⟩

end Series.Branch
end ConvexOrthogonal
