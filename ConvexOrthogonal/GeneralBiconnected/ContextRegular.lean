import ConvexOrthogonal.GeneralBiconnected.ContextInterior

/-! §4 le:21(b). Recover regularity of the pieces from the ambient
face tests. Only the listed children are inspected. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {i : J × Bank} {k : J} {xs ys : List (J × Bank)} {y : J × Bank}
    (ordered : Ordered T.vertices (T.paths.outer :: T.inner))

include ordered in
theorem kept_cycle (mem : xs ∈ T.paths.outer :: T.inner) (m : i ∈ xs)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (simple : T.graph.SimpleFace (S.walk xs)) : Kept S i :=
  (T.face_stretch ordered mem simple).kept m stars simple (List.Subset.refl _)
    (fun _ a => List.mem_flatMap.mpr ⟨_,a,List.mem_cons_self⟩)

include ordered in
theorem kept_open (m : i ∈ xs)
    (eq : T.paths.outer = xs ++ y :: ys ∨ T.paths.outer = (y :: ys) ++ xs)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (simple : T.graph.SimpleFace ((S.route y).start :: S.walk xs)) : Kept S i := by
  refine (T.path_stretch ordered eq simple).kept m stars simple (fun _ a => List.mem_cons_of_mem _ a) ?_
  intro j a
  rcases List.mem_cons.mp a with rfl | a
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,a,List.mem_cons_self⟩)

include ordered in
theorem regular_at (m : k ∈ S.keys)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (inner : ∀ ds ∈ T.graph.inner, T.graph.SimpleFace ds)
    (outer : ∀ i ∈ T.paths.outer, Kept S i) :
    (S.item k).1.RegularBoundary (S.item k).2.left (S.item k).2.right := by
  have side (b : Bank) : Kept S (k,b) := by
    obtain ⟨xs,hx,mem⟩ := List.mem_flatten.mp (T.onWalks.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨k,m,show (k,b) ∈ [(k,Bank.right),(k,Bank.left)] by cases b <;> simp⟩))
    rcases List.mem_cons.mp hx with rfl | h
    · exact outer _ mem
    exact T.kept_cycle ordered (List.mem_cons_of_mem _ h) mem stars
      (inner _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  refine ⟨?_,side .left,side .right⟩
  intro ds hd
  exact T.interior m (inner ds (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,hd⟩)))

include ordered in
theorem regular_closed (m : k ∈ S.keys)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (simple : ∀ ds ∈ T.graph.outer :: T.graph.inner, T.graph.SimpleFace ds) :
    (S.item k).1.RegularBoundary (S.item k).2.left (S.item k).2.right :=
  T.regular_at ordered m stars (fun _ h => simple _ (List.mem_cons_of_mem _ h)) fun _ h =>
    T.kept_cycle ordered List.mem_cons_self h stars (simple _ List.mem_cons_self)

include ordered in
theorem regular_open (m : k ∈ S.keys)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (simple : T.graph.RegularBoundary (S.left T.paths) (S.right T.paths)) :
    (S.item k).1.RegularBoundary (S.item k).2.left (S.item k).2.right := by
  refine T.regular_at ordered m stars simple.inner ?_
  intro x mx
  rcases List.mem_append.mp mx with a | b
  · exact T.kept_open ordered (ys:=T.paths.ls) (y:=T.paths.l) a (.inl rfl) stars simple.right
  exact T.kept_open ordered (ys:=T.paths.rs) (y:=T.paths.r) b (.inr rfl) stars simple.left

end ConvexOrthogonal.Oracle.Seam.Skeleton
