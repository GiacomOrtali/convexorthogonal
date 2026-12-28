import ConvexOrthogonal.GeneralBiconnected.ContextPartial

/-! §4 le:21(b). A closed context tests every sector and both
types of complete face. There are no distinguished exterior
angles of the parent in this case. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {J E : Type} {S : Seam J E} {k : J} {x : Item E}
    {u v : PoleSpec (Dart E)} {s : State u v} {T : Skeleton S}
    [DecidableEq E]

theorem retained (S : Seam J E) (j : J) {d} (m : d ∈ Plane.darts (S.item j).1.edges)
    (r : d ≠ (S.item j).2.right.start) (l : d ≠ (S.item j).2.left.start) :
    sectorSize (S.shape.sector d) = (S.item j).2.angle d := by
  have mem := (S.item j).2.partition.walks.mem_iff.mpr m
  rw [List.flatten_cons,(S.item j).2.cut] at mem
  have tail : d ∈ (S.item j).2.right.rest ++ (S.item j).2.left.rest ++
      (S.item j).1.inner.flatten := by simpa [Side.darts,r,l] using mem
  rw [(S.at_tail j tail).2.2]
  rcases List.mem_append.mp tail with h | h
  · exact ((List.mem_append.mp h).elim ((S.item j).2.right_measured _)
      ((S.item j).2.left_measured _)).symm
  obtain ⟨ds,hd,m⟩ := List.mem_flatten.mp h
  exact ((S.item j).2.internal ds hd).1 d m |>.symm

theorem Skeleton.sector_list (T : Skeleton S) (y : J × Bank) :
    (T.block y).map (sectorSize ∘ S.shape.sector) =
    sectorSize (S.join y) :: (T.branchAt y).tail.map (S.item y.1).2.angle := by
  rw [Skeleton.block,Series.Branch.darts,List.map_cons,T.first,Function.comp_apply,S.at_start]
  exact congrArg (List.cons _) (List.map_congr_left fun _ hd =>
    S.retained y.1 (T.tail y hd).1 (T.tail y hd).2.1 (T.tail y hd).2.2)

theorem Skeleton.hidden_total (T : Skeleton S) {j : J} {ds} (m : ds ∈ (T.branch j).others) :
    SectorSum ds S.shape.sector := by
  obtain ⟨hd,nr,nl⟩ := T.hidden m
  have eq : ds.map (sectorSize ∘ S.shape.sector) = ds.map (S.item j).2.angle := by
    refine List.map_congr_left (fun d h => S.retained j ?_ ?_ ?_)
    · exact (S.item j).2.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hd,h⟩)
    · exact fun e => nr (e ▸ h)
    · exact fun e => nl (e ▸ h)
  rw [SectorSum,eq,(S.item j).2.sectors ds hd]

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J]

theorem full_row (T : Skeleton S) (ys : List (J × Bank)) :
    (ys.flatMap (h.fill T).block).map (sectorSize ∘ h.put.shape.sector) =
      (ys.flatMap T.block).map (sectorSize ∘ S.shape.sector) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,ih,
      (h.fill T).sector_list,T.sector_list,(h.rows T y).2]
    rfl

theorem complete_result (old : T.graph.Convex S.shape) :
    (h.fill T).graph.Convex h.put.shape ∧
    (h.fill T).graph.cost h.put.shape =
      T.graph.cost S.shape + Item.cost x - Item.cost (S.item k) := by
  refine ⟨⟨?_,?_⟩,by have := h.lengthCost T; omega⟩
  · intro l m
    rcases List.mem_append.mp m with a | b
    · obtain ⟨ys,my,rfl⟩ := List.mem_map.mp a
      rw [SectorSum,h.full_row]
      exact old.1 _ (List.mem_append_left _ (List.mem_map_of_mem my))
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp b
    exact (h.fill T).hidden_total hj
  · intro f mf
    rcases List.mem_cons.mp mf with rfl | m
    · exact (h.face_word T.paths.outer .O).mp
        (old.2 (.O,T.graph.outer) List.mem_cons_self)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
    exact h.internal T (fun l g => old.2 (.I,l)
      (List.mem_cons_of_mem _ (List.mem_map_of_mem g))) l hl

end Replacement
end ConvexOrthogonal.Oracle.Seam
