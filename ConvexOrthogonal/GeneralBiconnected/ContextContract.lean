import ConvexOrthogonal.GeneralBiconnected.ContextSubstitution

/-! §4 le:21(b). Contract the incidence lists of a given embedding.
The order between two successive blocks is forced by the rotation of
the expanded star and the final dart on the incoming child side. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {x y : J × Bank} {d : Dart E}

theorem owner_block (h : d ∈ T.block x) : S.owner d.1 = x.1 :=
  S.home x.1 _ ((Plane.mem_darts _ _).mp
    ((T.branchAt x).vertices.mem_iff.mp (List.mem_append_left _ h)))

theorem block_unique (a : d ∈ T.block x) (b : d ∈ T.block y) : x = y := by
  have eq := (T.owner_block a).symm.trans (T.owner_block b)
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  change i = j at eq
  subst j
  cases u <;> cases v
  · rfl
  · exact ((T.branch i).disjoint _ b _ a rfl).elim
  · exact ((T.branch i).disjoint _ a _ b rfl).elim
  · rfl

theorem enters (x : J × Bank) : (S.route x).start ∈ T.block x := by
  rw [← T.first]
  exact List.mem_cons_self

theorem entrance {xs : List (J × Bank)} :
    (S.route x).start ∈ xs.flatMap T.block ↔ x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,m,g⟩ := List.mem_flatMap.mp h
    exact T.block_unique g (T.enters x) ▸ m
  exact fun h => List.mem_flatMap.mpr ⟨_,h,T.enters x⟩

private theorem arrival (rot : (S.item x.1).1.FollowsRotation)
    (last : (S.route x).darts.getLast? = some d) : d.twin ∈ T.block (opposite x) := by
  have step : (S.item x.1).1.Successor d (T.branchAt (opposite x)).d := by
    apply rot _ List.mem_cons_self
    rw [(S.item x.1).2.cut,T.first]
    have edge : CyclicNext ((S.route (opposite x)).darts ++ (S.route x).darts) d
        (S.route (opposite x)).start :=
      CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl
    rcases x with ⟨_,_|_⟩
    · exact edge
    · exact edge.rotate
  obtain ⟨ds,hd,turn⟩ := step
  let a := T.branchAt (opposite x)
  obtain ⟨z,last'⟩ : ∃ z, a.darts.getLast? = some z :=
    ⟨_,List.getLast?_eq_some_getLast (show a.darts ≠ [] by simp [Series.Branch.darts])⟩
  have prior := CyclicNext.wrap last' (show a.darts.head? = some a.d from rfl)
  rw [Series.Branch.darts,← a.block] at prior
  have nd := a.partition.vertices.symm.nodup (Plane.darts_nodup _ a.partition.unique)
  have eq := CyclicNext.predecessor_unique nd
    (a.split.mem_iff.mpr List.mem_cons_self) hd prior.rotate turn
  exact eq ▸ List.mem_of_mem_getLast? last'

theorem contract_order (rot : T.graph.FollowsRotation)
    (child : ∀ j, (S.item j).1.FollowsRotation) :
    Ordered T.vertices (T.paths.outer :: T.inner) := by
  intro l m x y step
  have mem : S.walk l ∈ T.graph.outer :: T.graph.inner := by
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m))
  have last := List.getLast?_eq_some_getLast
    (show (S.route x).darts ≠ [] by simp [Side.darts])
  have head : (S.route y).darts.head? = some (S.route y).start := rfl
  obtain ⟨ds,hd,turn⟩ := rot _ mem _ _ (step.across _ last head)
  obtain ⟨xs,hx,rfl⟩ := T.exposed_row hd turn.mem_target
  obtain ⟨p,hp⟩ := CyclicNext.preceding (T.entrance.mp turn.mem_target)
  have top : (T.block y).head? = some (S.route y).start := by
    rw [block,Series.Branch.darts,T.first]; rfl
  have prior := List.getLast?_eq_some_getLast
    (show T.block p ≠ [] by simp [block,Series.Branch.darts])
  have eq := CyclicNext.predecessor_unique
    (T.partitions.vertices.symm.nodup (Plane.darts_nodup _ T.edges_unique))
    hd hd (hp.across _ prior top) turn
  have key := T.block_unique (eq ▸ List.mem_of_mem_getLast? prior) (T.arrival (child _) last)
  exact ⟨xs,hx,key ▸ hp⟩

end ConvexOrthogonal.Oracle.Seam.Skeleton
