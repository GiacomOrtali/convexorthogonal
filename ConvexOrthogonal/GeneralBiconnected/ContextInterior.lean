import ConvexOrthogonal.GeneralBiconnected.ContextPaths

/-! §4 le:21(b). Each pole block is a sublist of an expanded star.
A simple ambient face thus gives a simple child side, including the
terminal pole. At that pole the departure recorded by the ambient
face can be on a different child. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {i j : J × Bank} {k : J} {xs ys : List (J × Bank)} {ds : List (Dart E)}

theorem expanded_vertex (m : k ∈ S.keys) (v : ds ∈ (S.item k).1.vertices) :
    ∃ r ∈ T.graph.vertices, ds ⊆ r := by
  have pole (b : Bank) : ∃ r ∈ T.graph.vertices,
      (T.branchAt (k,b)).before ++ (T.branchAt (k,b)).after ⊆ r := by
    have occ : (k,b) ∈ T.vertices.flatten :=
      T.atVertices.mem_iff.mpr (List.mem_flatMap.mpr ⟨k,m,by cases b <;> simp⟩)
    obtain ⟨w,hw,g⟩ := List.mem_flatten.mp occ
    refine ⟨w.flatMap T.block,List.mem_append_left _ (List.mem_map_of_mem hw),?_⟩
    intro d hd
    refine List.mem_flatMap.mpr ⟨_,g,?_⟩
    rw [block,Series.Branch.darts,← (T.branchAt _).block]
    exact List.perm_append_comm.mem_iff.mp hd
  rcases List.mem_cons.mp ((T.branch k).U.split.mem_iff.mp v) with rfl | other
  · exact pole .right
  rcases List.mem_cons.mp ((T.branch k).split.mem_iff.mp other) with rfl | rest
  · exact pole .left
  exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,rest⟩),List.Subset.refl _⟩

theorem interior (m : k ∈ S.keys) (simple : T.graph.SimpleFace ds) :
    (S.item k).1.SimpleFace ds := by
  intro r hr d hd e he
  obtain ⟨w,hw,sub⟩ := T.expanded_vertex m hr
  exact simple _ hw d (sub hd) e (sub he)

private theorem only_first (h : (S.route j).start ∈ (S.route i).darts) : j = i := by
  rcases List.mem_cons.mp h with e | m
  · exact S.start_injective j i e
  have tail : (S.route j).start ∈
      (S.item i.1).2.right.rest ++ (S.item i.1).2.left.rest ++ (S.item i.1).1.inner.flatten := by
    apply List.mem_append_left
    rcases i with ⟨_,_|_⟩
    · exact List.mem_append_right _ m
    exact List.mem_append_left _ m
  have ne := (separate (S.item i.1).2.partition (S.item i.1).2.cut).2 _ tail
  exact (S.away (S.route_owner i h) ne.1 ne.2 j rfl).elim

theorem end_pole (m : i.1 ∈ S.keys) (v : xs ∈ T.vertices)
    (link : CyclicNext xs (opposite i) j) (diff : Distinct xs)
    (simple : T.graph.SimpleFace ds) (all : (S.route i).darts ⊆ ds)
    (next : (S.route j).start ∈ ds) :
    (S.item i.1).1.SimpleFace ((S.route (opposite i)).start :: (S.route i).darts) := by
  have a : opposite i ∈ xs := List.mem_reverse.mp link.reverse.mem_target
  have distinct : j ≠ i := by
    rintro rfl
    have := diff _ a _ link.mem_target rfl
    rcases j with ⟨_,_|_⟩ <;> simp [opposite] at this
  have avoid {r : List (Dart E)} (hr : r ∈ (S.item i.1).1.vertices)
      (last : (S.route (opposite i)).start ∈ r) {d} (hd : d ∈ r) (first : d ∈ (S.route i).darts) :
      False := by
    obtain ⟨w,hw,sub⟩ := T.expanded_vertex m hr
    have expanded : xs.flatMap T.block ∈ T.graph.vertices :=
      List.mem_append_left _ (List.mem_map_of_mem v)
    obtain rfl := Lens.Boundary.unique T.partitions hw expanded (sub last) (T.entrance.mpr a)
    have e := simple _ hw _ (T.entrance.mpr link.mem_target) _ (sub hd) next (all first)
    exact distinct (only_first (e.symm ▸ first))
  intro r hr d hd e he p q
  rcases List.mem_cons.mp p with rfl | p <;> rcases List.mem_cons.mp q with rfl | q
  · exact rfl
  · exact (avoid hr hd he q).elim
  · exact (avoid hr he hd p).elim
  exact T.interior m (simple.subset all) _ hr _ hd _ he p q

def Kept (S : Seam J E) (i : J × Bank) :=
  (S.item i.1).1.SimpleFace ((S.route (opposite i)).start :: (S.route i).darts)

variable {T}
theorem Stretch.kept (h : T.Stretch xs ys) (m : i ∈ xs)
    (stars : ∀ v ∈ T.vertices, Distinct v)
    (simple : T.graph.SimpleFace ds) (all : S.walk xs ⊆ ds)
    (start : ∀ j ∈ ys, (S.route j).start ∈ ds) : Kept S i := by
  obtain ⟨v,hv,j,mj,link⟩ := h.link i m
  exact T.end_pole (T.used (h.covered m)) hv link (stars v hv) simple
    (fun _ a => all (List.mem_flatMap.mpr ⟨_,m,a⟩)) (start _ mj)

end ConvexOrthogonal.Oracle.Seam.Skeleton
