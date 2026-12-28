import ConvexOrthogonal.GeneralBiconnected.ContextMeets

/-! §4 le:21(b). Recover the simplicity requirements at the contracted
level. In the partial version, visits on the two open walks are
counted separately, including the terminal pole each time. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {xs ys : List (J × Bank)} {y : J × Bank}
    (ordered : Ordered T.vertices (T.paths.outer :: T.inner))

include ordered in
theorem face_stretch (mem : xs ∈ T.paths.outer :: T.inner)
    (simple : T.graph.SimpleFace (S.walk xs)) : T.Stretch xs xs := by
  refine ⟨T.contract_meet simple,fun _ m => T.on_row mem m,List.Subset.refl _,?_⟩
  intro i hi
  obtain ⟨j,hj,step⟩ := Route.next_exists hi
  obtain ⟨v,hv,link⟩ := ordered xs mem i j step
  exact ⟨v,hv,j,hj,link⟩

private theorem next_on_path {i} (m : i ∈ xs) :
    ∃ j ∈ y :: xs, CyclicNext (xs ++ y :: ys) i j := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  cases b with
  | nil => exact ⟨y,List.mem_cons_self,a,y::ys,by simp,rfl⟩
  | cons j b => exact ⟨j,by simp,a,j :: (b ++ y :: ys),by simp,rfl⟩

include ordered in
theorem path_stretch
    (eq : T.paths.outer = xs ++ y :: ys ∨ T.paths.outer = (y :: ys) ++ xs)
    (simple : T.graph.SimpleFace ((S.route y).start :: S.walk xs)) : T.Stretch xs (y :: xs) := by
  have sub : xs ⊆ T.paths.outer := by
    rcases eq with e | e
    · rw [e]; exact List.subset_append_left _ _
    rw [e]; exact List.subset_append_right _ _
  refine ⟨T.contract_terminal simple,fun _ m => T.on_row List.mem_cons_self (sub m),
    fun _ m => List.mem_cons_of_mem _ m,?_⟩
  intro i hi
  obtain ⟨j,mj,step⟩ := next_on_path (ys:=ys) (y:=y) hi
  have step' : CyclicNext T.paths.outer i j := by
    rcases eq with e | e
    · rw [e]; exact step
    rw [e]; exact step.rotate
  obtain ⟨v,hv,link⟩ := ordered _ List.mem_cons_self i j step'
  exact ⟨v,hv,j,mj,link⟩

variable (conn : T.graph.DartConnected) (many : 2 ≤ S.keys.length)
include ordered conn many

theorem contract_closed (simple : ∀ l ∈ T.graph.outer :: T.graph.inner, T.graph.SimpleFace l) :
    Simple T.vertices (T.paths.outer :: T.inner) := by
  have st (f) (m : f ∈ T.paths.outer :: T.inner) : T.Stretch f f := by
    apply T.face_stretch ordered m
    apply simple
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m))
  refine ⟨stars_distinct ?_ conn many,fun f m => (st f m).distinct conn many,
    fun v hv f m => (st f m).meet v hv⟩
  intro i mi
  obtain ⟨f,m,h⟩ := List.mem_flatten.mp (T.onWalks.mem_iff.mpr (T.atVertices.mem_iff.mp mi))
  exact ⟨f,f,h,st f m⟩

theorem contract_open
    (simple : T.graph.RegularBoundary (S.left T.paths) (S.right T.paths)) :
    OpenSimple T.vertices T.inner T.paths := by
  have st (f) (m : f ∈ T.inner) : T.Stretch f f :=
    T.face_stretch ordered (List.mem_cons_of_mem _ m)
      (simple.inner _ (List.mem_append_left _ (List.mem_map_of_mem m)))
  have l : T.Stretch (T.paths.l :: T.paths.ls) (T.paths.r :: T.paths.l :: T.paths.ls) :=
    T.path_stretch ordered (ys:=T.paths.rs) (.inr rfl) simple.left
  have r : T.Stretch (T.paths.r :: T.paths.rs) (T.paths.l :: T.paths.r :: T.paths.rs) :=
    T.path_stretch ordered (ys:=T.paths.ls) (.inl rfl) simple.right
  refine ⟨⟨stars_distinct ?_ conn many,fun f m => (st f m).distinct conn many,
      fun v hv f m => (st f m).meet v hv⟩,
    l.distinct conn many,r.distinct conn many,l.meet,r.meet⟩
  intro i mi
  obtain ⟨f,m,h⟩ := List.mem_flatten.mp (T.onWalks.mem_iff.mpr (T.atVertices.mem_iff.mp mi))
  rcases List.mem_cons.mp m with rfl | m
  · rcases List.mem_append.mp h with k | k
    · exact ⟨_,_,k,r⟩
    exact ⟨_,_,k,l⟩
  exact ⟨f,f,h,st f m⟩

end ConvexOrthogonal.Oracle.Seam.Skeleton
