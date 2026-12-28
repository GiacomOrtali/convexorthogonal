import ConvexOrthogonal.GeneralBiconnected.ContextContract

/-! §4 le:21(b). Projection of a walk onto the labels of the pieces.
At hidden vertices the label is unchanged. At a shared vertex it
changes only between incident blocks. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)

theorem contract_walk {d e : Dart E} (p : Relation.EqvGen T.graph.DartStep d e) :
    Relation.EqvGen T.Contacts (S.owner d.1) (S.owner e.1) := by
  induction p with
  | rel x y h =>
    rcases h with ⟨l,hl,hx,hy⟩ | ⟨_,rfl⟩
    · rcases List.mem_append.mp hl with front | back
      · obtain ⟨xs,m,rfl⟩ := List.mem_map.mp front
        obtain ⟨⟨j,b⟩,mi,dx⟩ := List.mem_flatMap.mp hx
        obtain ⟨⟨k,c⟩,mj,dy⟩ := List.mem_flatMap.mp hy
        rw [T.owner_block dx,T.owner_block dy]
        exact .rel _ _ ⟨xs,m,b,c,mi,mj⟩
      obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp back
      have same {z} (a : z ∈ l) : S.owner z.1 = j :=
        S.home j _ ((Plane.mem_darts _ _).mp ((S.item j).2.partition.vertices.mem_iff.mp
          (List.mem_flatten.mpr ⟨_,(T.hidden mem).1,a⟩)))
      rw [same hx,same hy]
      exact .refl _
    exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

theorem contract_connected (h : T.graph.DartConnected) :
    ∀ i ∈ S.keys, ∀ j ∈ S.keys, Relation.EqvGen T.Contacts i j := by
  intro i hi j hj
  have mark (z : J) (hz : z ∈ S.keys) :
      (S.route (z,.right)).start ∈ Plane.darts T.graph.edges := by
    apply (Plane.mem_darts _ _).mpr
    exact List.mem_flatMap.mpr ⟨_,hz,(Plane.mem_darts _ _).mp
      ((T.branchAt (z,.right)).vertices.mem_iff.mp
        (List.mem_append_left _ (T.enters _)))⟩
  have p := T.contract_walk (h _ (mark i hi) _ (mark j hj))
  rw [T.owner_block (T.enters _),T.owner_block (T.enters _)] at p
  exact p

theorem contract (rot : T.graph.FollowsRotation) (joined : T.graph.DartConnected)
    (reg : S.Regular) (orders : ∀ j, (S.item j).1.FollowsRotation)
    (links : ∀ j, (S.item j).1.DartConnected) : Embedded T :=
  ⟨T.contract_order rot orders,T.contract_connected joined,reg,orders,links⟩

end ConvexOrthogonal.Oracle.Seam.Skeleton
