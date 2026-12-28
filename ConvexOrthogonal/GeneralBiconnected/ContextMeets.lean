import ConvexOrthogonal.GeneralBiconnected.ContextCrossing

/-! §4 le:21(b). Read the visits of a contracted path on its expanded
walk. For an open path the one extra entrance denotes its terminal
vertex. With two or more pieces, a repeated piece on a simple path
or a repeated endpoint in one star would prevent any exit. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {x y : J × Bank} {xs ys : List (J × Bank)}

theorem contract_meet (closed : T.graph.SimpleFace (S.walk xs)) : MeetsOnce T.vertices xs := by
  intro r mr i hi j hj a b
  apply S.start_injective
  exact closed _ (List.mem_append_left _ (List.mem_map_of_mem mr))
    _ (T.entrance.mpr hi) _ (T.entrance.mpr hj)
    (List.mem_flatMap.mpr ⟨_,a,List.mem_cons_self⟩)
    (List.mem_flatMap.mpr ⟨_,b,List.mem_cons_self⟩)

theorem contract_terminal (closed : T.graph.SimpleFace ((S.route x).start :: S.walk xs)) :
    MeetsOnce T.vertices (x :: xs) := by
  have visit (z) (m : z ∈ x :: xs) :
      (S.route z).start ∈ (S.route x).start :: S.walk xs := by
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)
  intro r mr i hi j hj a b
  apply S.start_injective
  exact closed _ (List.mem_append_left _ (List.mem_map_of_mem mr))
    _ (T.entrance.mpr hi) _ (T.entrance.mpr hj) (visit _ a) (visit _ b)

structure Stretch (T : Skeleton S) (xs ys : List (J × Bank)) : Prop where
  meet : MeetsOnce T.vertices ys
  covered : xs ⊆ T.vertices.flatten
  contained : xs ⊆ ys
  link : ∀ i ∈ xs, ∃ v ∈ T.vertices, ∃ j ∈ ys, CyclicNext v (opposite i) j

private theorem both_banks (e : x.1 = y.1) (ne : x ≠ y) (a : x ∈ xs) (b : y ∈ xs)
    {z : J × Bank} (same : z.1 = x.1) : z ∈ xs := by
  rcases x with ⟨j,l⟩
  rcases y with ⟨k,r⟩
  rcases z with ⟨i,u⟩
  change j = k at e
  change i = j at same
  subst i k
  cases l <;> cases r <;> cases u <;> first | exact a | exact b | exact (ne rfl).elim

private theorem leaves (a : x ∈ xs) (b : y ∈ xs) (e : x.1 = y.1) (ne : x ≠ y)
    (m : xs ⊆ T.vertices.flatten) (conn : T.graph.DartConnected) (many : 2 ≤ S.keys.length) :
    ∃ i ∈ xs, opposite i ∈ xs ∧ ∃ v ∈ T.vertices,
      ∃ j, CyclicNext v (opposite i) j ∧ j.1 ≠ i.1 := by
  obtain ⟨v,hv,z,j,link,key,out⟩ := T.crossing conn many (T.used (m a))
  have inv : opposite (opposite z) = z := by rcases z with ⟨_,_|_⟩ <;> rfl
  refine ⟨opposite z,both_banks e ne a b key,?_,v,hv,j,?_,fun h => out (h.trans key)⟩
  · rw [inv]; exact both_banks e ne a b key
  rw [inv]; exact link

variable {T}

theorem Stretch.distinct (g : T.Stretch xs ys)
    (conn : T.graph.DartConnected) (many : 2 ≤ S.keys.length) : Distinct xs := by
  intro x a y b e
  by_contra ne
  obtain ⟨i,m,n,v,hv,j,cy,out⟩ := T.leaves a b e ne g.covered conn many
  obtain ⟨w,hw,k,mk,link⟩ := g.link i m
  have ij := Route.across_blocks T.rows_unique hv hw cy link
  have src : opposite i ∈ v := List.mem_reverse.mp cy.reverse.mem_target
  have eq := g.meet v hv _ src _ cy.mem_target (g.contained n) (ij.symm ▸ mk)
  have same := congrArg Prod.fst eq.symm
  exact out same

theorem stars_distinct (covered : ∀ i ∈ T.vertices.flatten,
    ∃ xs ys, i ∈ xs ∧ T.Stretch xs ys)
    (conn : T.graph.DartConnected) (many : 2 ≤ S.keys.length) :
    ∀ v ∈ T.vertices, Distinct v := by
  intro v hv x a y b e
  by_contra ne
  have sub : v ⊆ T.vertices.flatten := fun _ h => List.mem_flatten.mpr ⟨v,hv,h⟩
  obtain ⟨i,m,n,w,hw,j,cy,out⟩ := T.leaves a b e ne sub conn many
  obtain ⟨xs,ys,mi,g⟩ := covered i (sub m)
  obtain ⟨q,hq,k,mk,link⟩ := g.link i mi
  obtain ⟨z,mz,step⟩ := Route.next_exists n
  obtain rfl := Route.across_blocks T.rows_unique hv hw step cy
  have eq := Route.across_blocks T.rows_unique hv hq step link
  have same := g.meet v hv _ m _ mz (g.contained mi) (eq.symm ▸ mk)
  exact out (congrArg Prod.fst same.symm)

end ConvexOrthogonal.Oracle.Seam.Skeleton
