import ConvexOrthogonal.GeneralBiconnected.OracleSkeleton
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-!
# §5.3. Connectivity after substituting every skeleton edge

At a common skeleton vertex the two incident branch blocks lie in the
same assembled rotation. Each child walk lifts across both poles,
so walks in the line graph of the skeleton lift to dart walks.
-/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (B : Skeleton S)

def Contacts (i j : J) : Prop :=
  ∃ l ∈ B.vertices, ∃ a b, (i,a) ∈ l ∧ (j,b) ∈ l

private theorem occurrence {j : J} (hj : j ∈ S.keys) (b : Bank) :
    ∃ l ∈ B.vertices, (j,b) ∈ l := by
  apply List.mem_flatten.mp
  apply B.atVertices.mem_iff.mpr
  exact List.mem_flatMap.mpr ⟨j,hj,by cases b <;> simp⟩

private theorem key {j : J} {a l} (hl : l ∈ B.vertices) (h : (j,a) ∈ l) : j ∈ S.keys := by
  obtain ⟨k,hk,hx⟩ := List.mem_flatMap.mp
    (B.atVertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hl,h⟩))
  simp at hx
  rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hk

private theorem pole {j : J} (hj : j ∈ S.keys) (a : Bank) :
    ∃ l ∈ B.graph.vertices, B.block (j,a) ⊆ l := by
  obtain ⟨l,hl,hm⟩ := B.occurrence hj a
  exact ⟨l.flatMap B.block,List.mem_append_left _ (List.mem_map_of_mem hl),
    fun _ hd => List.mem_flatMap.mpr ⟨_,hm,hd⟩⟩

private theorem larger {j : J} (hj : j ∈ S.keys) {l} (hl : l ∈ (S.item j).1.vertices) :
    ∃ w ∈ B.graph.vertices, l ⊆ w := by
  rcases List.mem_cons.mp ((B.branch j).U.split.mem_iff.mp hl) with rfl | other
  · obtain ⟨w,hw,sub⟩ := B.pole hj .right
    refine ⟨_,hw,?_⟩
    change (B.branch j).U.darts ⊆ w at sub
    rw [Series.Branch.darts,← (B.branch j).U.block] at sub
    exact fun _ h => sub (List.perm_append_comm.mem_iff.mp h)
  rcases List.mem_cons.mp ((B.branch j).split.mem_iff.mp other) with rfl | rest
  · obtain ⟨w,hw,sub⟩ := B.pole hj .left
    refine ⟨_,hw,?_⟩
    change (B.branch j).V.darts ⊆ w at sub
    rw [Series.Branch.darts,← (B.branch j).V.block] at sub
    exact fun _ h => sub (List.perm_append_comm.mem_iff.mp h)
  · exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hj,rest⟩),List.Subset.refl _⟩

private theorem lift_walk {j : J} (hj : j ∈ S.keys) {d e}
    (p : Relation.EqvGen (S.item j).1.DartStep d e) :
    Relation.EqvGen B.graph.DartStep d e := by
  induction p with
  | rel x y h =>
    apply Relation.EqvGen.rel
    rcases h with ⟨l,hl,hx,hy⟩ | ⟨he,eq⟩
    · obtain ⟨w,hw,sub⟩ := B.larger hj hl
      exact .inl ⟨_,hw,sub hx,sub hy⟩
    · exact .inr ⟨List.mem_flatMap.mpr ⟨_,hj,he⟩,eq⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

private theorem start (j : J) (a : Bank) :
    (B.branchAt (j,a)).d ∈ Plane.darts (S.item j).1.edges :=
  (B.branchAt (j,a)).vertices.mem_iff.mp (List.mem_append_left _ List.mem_cons_self)

theorem connected (child : ∀ j ∈ S.keys, (S.item j).1.DartConnected)
    (join : ∀ i ∈ S.keys, ∀ j ∈ S.keys, Relation.EqvGen B.Contacts i j) :
    B.graph.DartConnected := by
  let anchor (i : J) := (B.branchAt (i,.right)).d
  have reach (i j) (p : Relation.EqvGen B.Contacts i j) :
      Relation.EqvGen B.graph.DartStep (anchor i) (anchor j) := by
    induction p with
    | rel i j h =>
      obtain ⟨l,hl,a,b,ha,hb⟩ := h
      have hi := B.key hl ha
      have hj := B.key hl hb
      have bridge : B.graph.DartStep (B.branchAt (i,a)).d (B.branchAt (j,b)).d :=
        .inl ⟨l.flatMap B.block,List.mem_append_left _ (List.mem_map_of_mem hl),
          List.mem_flatMap.mpr ⟨_,ha,List.mem_cons_self⟩,
          List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩⟩
      exact .trans _ _ _ (B.lift_walk hi (child i hi _ (B.start i .right) _ (B.start i a)))
        (.trans _ _ _ (.rel _ _ bridge)
          (B.lift_walk hj (child j hj _ (B.start j b) _ (B.start j .right))))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  intro d hd e he
  obtain ⟨i,hi,di⟩ := List.mem_flatMap.mp ((Plane.mem_darts _ _).mp hd)
  obtain ⟨j,hj,ej⟩ := List.mem_flatMap.mp ((Plane.mem_darts _ _).mp he)
  exact .trans _ _ _ (B.lift_walk hi
    (child _ hi d ((Plane.mem_darts _ _).mpr di) _ (B.start i .right)))
    (.trans _ _ _ (reach _ _ (join _ hi _ hj)) (B.lift_walk hj
      (child _ hj _ (B.start j .right) e ((Plane.mem_darts _ _).mpr ej))))

end ConvexOrthogonal.Oracle.Seam.Skeleton
