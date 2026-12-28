import ConvexOrthogonal.GeneralBiconnected.ContextBlocks

/-! §4 le:21(b). The ambient angles on the skeleton are determined
by the incoming sectors and the two angles at the enclosing poles.
The stars inside the components instead obey their own equations. -/
namespace ConvexOrthogonal.Oracle.Seam
open PartialShape
variable {J E : Type} {S : Seam J E} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}
    {T : Skeleton S} {p : PartialShape T.graph}

/-- Identification of a partial context with its component drawing
and its two boundary paths. -/
structure Reads [DecidableEq E] (T : Skeleton S) (p : PartialShape T.graph) (q : State a b) : Prop where
  shape : p.shape = S.shape
  left : p.left = S.left T.paths
  right : p.right = S.right T.paths
  state : p.HasState q

theorem Skeleton.hidden (T : Skeleton S) {j : J} {ds} (m : ds ∈ (T.branch j).others) :
    ds ∈ (S.item j).1.vertices ∧ (S.item j).2.right.start ∉ ds ∧
    (S.item j).2.left.start ∉ ds := by
  refine ⟨(T.branch j).U.split.mem_iff.mpr (List.mem_cons_of_mem _
    ((T.branch j).split.mem_iff.mpr (List.mem_cons_of_mem _ m))),?_,?_⟩
  · rw [← T.right j,← (T.branch j).startU]
    exact fun h => ((T.branch j).other m h).1 rfl
  · rw [← T.left j,← (T.branch j).startV]
    exact fun h => ((T.branch j).other m h).2 rfl

theorem Skeleton.exposed_row (T : Skeleton S) {y : J × Bank} {ds}
    (m : ds ∈ T.graph.vertices) (start : (S.route y).start ∈ ds) :
    ∃ ys ∈ T.vertices, ys.flatMap T.block = ds := by
  rcases List.mem_append.mp m with f | f
  · exact List.mem_map.mp f
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp f
  obtain ⟨hd,nr,nl⟩ := T.hidden hj
  have own := S.home j _ ((Plane.mem_darts _ _).mp ((S.item j).2.partition.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨ds,hd,start⟩)))
  exact (S.away own (fun e => nr (e ▸ start)) (fun e => nl (e ▸ start)) y rfl).elim

variable [DecidableEq E]

theorem Reads.angle (g : Reads T p q) {d} (m : d ∈ Plane.darts T.graph.edges) :
    p.angle d = S.angle T.paths q d := by
  by_cases r : d = p.right.start
  · rw [r,← g.state.2.2.2.1.spec.2.2,g.right,S.angle_u]
  by_cases l : d = p.left.start
  · rw [l,← g.state.2.2.2.2.spec.2.2,g.left,S.angle_v _ _ T.partitions T.cut]
  have tail : d ∈ p.right.rest ++ p.left.rest ++ T.graph.inner.flatten := by
    have mem := p.partition.walks.mem_iff.mpr m
    rw [List.flatten_cons,p.cut] at mem
    simpa [Side.darts,r,l] using mem
  have eq : p.angle d = sectorSize (p.shape.sector d) := by
    rcases List.mem_append.mp tail with h | h
    · exact (List.mem_append.mp h).elim (p.right_measured _) (p.left_measured _)
    obtain ⟨f,hf,hd⟩ := List.mem_flatten.mp h
    exact (p.internal _ hf).1 d hd
  rw [g.shape] at eq
  rw [g.left,g.right] at tail
  exact eq.trans (S.measured T.paths q T.partitions T.cut tail).symm

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J] (g : Reads T p q)
include g

theorem common (xs) (m : xs ∈ T.vertices) :
    (xs.flatMap T.block).map p.angle =
      (xs.flatMap T.block).map (h.put.angle T.paths q) := by
  have eq : (xs.flatMap T.block).map p.angle =
      (xs.flatMap T.block).map (S.angle T.paths q) := by
    apply List.map_congr_left
    exact fun _ d => g.angle (T.partitions.vertices.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),d⟩))
  have new := (h.fill T).all_values q xs
  rw [h.blocks,h.values] at new
  exact eq.trans ((T.all_values q xs).trans new.symm)

theorem totals (ds) (m : ds ∈ (h.fill T).graph.vertices) :
    (ds.map (h.put.angle T.paths q)).sum = 4 := by
  rcases List.mem_append.mp m with f | f
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp f
    rw [h.blocks,← h.common g xs hx]
    exact p.sectors _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp f
  obtain ⟨hd,nr,nl⟩ := (h.fill T).hidden hj
  exact h.put.old_vertex T.paths q j hd nr nl

theorem record {c : PoleSpec (Dart E)} {r : PortRecord c} (y : J × Bank)
    (m : p.MatchesAt (S.route y).start r) :
    PoleOrder (h.fill T).graph (h.put.route y).start r.block ∧ h.put.Inside T.paths q r := by
  obtain ⟨⟨head,i,j,old,bk⟩,inside,_⟩ := m.spec
  have start : (S.route y).start ∈ i ++ j :=
    List.perm_append_comm.mem_iff.mp (by rw [bk]; exact List.mem_of_mem_head? head)
  obtain ⟨xs,hx,e⟩ := T.exposed_row old start
  refine ⟨⟨head.trans (congrArg some (h.starts y).symm),i,j,
    List.mem_append_left _ (List.mem_map.mpr ⟨xs,hx,by rw [h.blocks,e]⟩),bk⟩,?_⟩
  rw [Inside,inside]
  apply List.map_congr_left
  intro d hd
  have m : d ∈ i ++ j := List.perm_append_comm.mem_iff.mp (by
    rw [bk]; exact List.drop_subset _ _ hd)
  exact congrArg Int.toNat (List.map_inj_left.mp (h.common g xs hx) _ (e ▸ m))

end Replacement
end ConvexOrthogonal.Oracle.Seam
