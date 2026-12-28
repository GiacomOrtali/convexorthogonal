import ConvexOrthogonal.GeneralBiconnected.OracleSkeletonSlots
import ConvexOrthogonal.SeriesParallel.CutRotation

/-! §5.3. Successors after simultaneous substitution of nonempty
ordered blocks. A cyclic step is inside one block or crosses between
two consecutive blocks, including the wrap of a one-block list. -/
namespace ConvexOrthogonal
namespace CyclicNext
variable {X Y : Type} {x y : X} {xs : List X} {i j : Y}

theorem preceding (hm : y ∈ xs) : ∃ x, CyclicNext xs x y := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hm
  rw [eq]
  have ne : y :: r ++ l ≠ [] := by simp
  exact ⟨_,(wrap (List.getLast?_eq_some_getLast ne) rfl).rotate⟩

theorem across (h : CyclicNext xs x y) (f : X → List Y)
    (last : (f x).getLast? = some i) (head : (f y).head? = some j) :
    CyclicNext (xs.flatMap f) i j := by
  obtain ⟨l,r,eq,hy⟩ := h
  have hh : ((r ++ l ++ [x]).flatMap f).head? = some j := by
    obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp hy
    rw [e,List.flatMap_cons,List.head?_append,head]
    rfl
  have hl : ((r ++ l ++ [x]).flatMap f).getLast? = some i := by
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.getLast?_append,last]
    rfl
  have link := wrap hl hh
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] at link
  have step := link.rotate
  rw [eq,List.flatMap_append,List.flatMap_cons]
  simpa only [List.append_assoc] using step

private theorem adjacent {a : Y} {ys : List Y} (h : j ∈ ys) :
    ∃ i, List.IsInfix [i,j] (a :: ys) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp h
  have ne : a :: l ≠ [] := by simp
  obtain ⟨m,hm⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  refine ⟨(a :: l).getLast ne,m,r,?_⟩
  rw [eq,← List.cons_append]
  conv => rhs; rw [hm]
  simp

theorem flat_cases (f : X → List Y) (ne : ∀ x, f x ≠ [])
    (nd : (xs.flatMap f).Nodup) (h : CyclicNext (xs.flatMap f) i j) :
    (∃ y ∈ xs, List.IsInfix [i,j] (f y)) ∨
    (∃ x y, CyclicNext xs x y ∧ (f x).getLast? = some i ∧ (f y).head? = some j) := by
  have eq {k} (link : CyclicNext (xs.flatMap f) k j) : k = i :=
    Route.next_unique ((List.reverse_perm _).symm.nodup nd) link.reverse h.reverse
  obtain ⟨y,hy,hj⟩ := List.mem_flatMap.mp h.mem_target
  obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil (ne y)
  rw [e] at hj
  rcases List.mem_cons.mp hj with rfl | hm
  · obtain ⟨x,hx⟩ := preceding hy
    have last := List.getLast?_eq_some_getLast (ne x)
    have head : (f y).head? = some j := by rw [e]; rfl
    have same := eq (hx.across f last head)
    exact .inr ⟨x,y,hx,by rw [← same]; exact last,head⟩
  · obtain ⟨k,inside⟩ := adjacent (a:=a) hm
    rw [← e] at inside
    have sub : List.IsInfix (f y) (xs.flatMap f) := by
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hy
      exact ⟨l.flatMap f,r.flatMap f,by simp [List.append_assoc]⟩
    have same := eq (of_pair (inside.trans sub))
    exact .inl ⟨y,hy,same ▸ inside⟩

end CyclicNext
end ConvexOrthogonal
