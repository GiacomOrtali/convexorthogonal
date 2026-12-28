import ConvexOrthogonal.PlaneGraphs.RecoveryScan

/-! §§3.4 and 6. The charged decoder consumes the integer flow on
the actual subdivided solver graph, restricted to first halves. -/
namespace ConvexOrthogonal.Plane.Report
open Flow External
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices)

theorem read_correct (T : I.net.Spanning G.treeRoot) (hi : G.Incidences)
    (bal : ∑ x, I.supply x = 0)
    (w : G.ArcIx ⊕ G.TreeIx → ℤ)
    (h : I.net.AugOptimal (T.artificial (I.net.gamma I.cap + 1))
      I.cap (Network.excess I.supply) I.supply (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    Correct G true (I.net.value (lift (w ∘ Sum.inl))) (read I w).2 := by
  obtain ⟨_,decision⟩ := Network.augmented_decision I.net (T.connected _) bal le_rfl
    I.nonnegative_capacity I.nonnegative_cost (fun _ => le_rfl) (T.price _)
  rcases decision _ _ h with ⟨zero,opt⟩ | ⟨⟨e,hit⟩,no⟩
  · exact success I ((tree_test G _).mpr zero) hi _
      (I.load_optimal List.mem_finRange opt)
  · exact failure I (fun q => hit ((tree_test G _).mp q e)) _
      (mt (indexed_feasible_iff I hi).mpr no)

theorem read_inner_correct (T : I.innerNet.Spanning (innerRoot I)) (hi : G.Incidences)
    (bal : ∑ x, I.supply x = 0)
    (w : I.InnerArc ⊕ InnerTreeIx I → ℤ)
    (h : I.innerNet.AugOptimal (T.artificial (I.innerNet.gamma I.innerCap + 1))
      I.innerCap (Network.excess I.innerSupply) I.innerSupply (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    Correct G false (I.innerNet.value (lift (w ∘ Sum.inl))) (readInner I w).2 := by
  have hu (e) : 0 ≤ I.innerCap e := I.nonnegative_capacity e.val
  have hc (e) : 0 ≤ I.innerNet.cost e := I.nonnegative_cost e.val
  obtain ⟨_,decision⟩ := Network.augmented_decision I.innerNet (T.connected _)
    (I.inner_balanced bal) le_rfl hu hc (fun _ => le_rfl) (T.price _)
  rcases decision _ _ h with ⟨zero,opt⟩ | ⟨⟨e,hit⟩,no⟩
  · exact success I ((inner_test I _).mpr zero) hi _
      (I.load_inner_optimal List.mem_finRange opt)
  · exact failure I (fun q => hit ((inner_test I _).mp q e)) _
      (mt (inner_real_feasible I hi).mpr no)

variable (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)

include part rot conn faces_ne degree deg orient euler

theorem th_1_read (T : I.net.Spanning G.treeRoot)
    (S : Solver) (K : Rounder) (hk : KangPayor K)
    (ok : (job I T).Exact (S.output (job I T))) :
    let w := result I T S K
    Correct G true (I.net.value (lift (w ∘ Sum.inl))) (read I w).2 ∧
      (read I w).1 ≤ 450 * G.vertices.length := by
  have inpt := (job_spec I T part rot conn faces_ne degree deg orient euler).1
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  exact ⟨read_correct I T (part.incidences degree orient) (part.supply I ho euler) _
    (Network.tree_answer T S K I.cap I.supply hk inpt ok),
    read_bound I part deg euler ho _⟩

theorem th_internal_read (T : I.innerNet.Spanning (innerRoot I))
    (S : Solver) (K : Rounder) (hk : KangPayor K)
    (ok : (innerJob I T).Exact (S.output (innerJob I T))) :
    let w := innerResult I T S K
    Correct G false (I.innerNet.value (lift (w ∘ Sum.inl))) (readInner I w).2 ∧
      (readInner I w).1 ≤ 450 * G.vertices.length := by
  have inpt := (inner_job_spec I T part rot conn faces_ne degree deg orient euler).1
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  exact ⟨read_inner_correct I T (part.incidences degree orient) (part.supply I ho euler) _
    (Network.tree_answer T S K I.innerCap I.innerSupply hk inpt ok),
    inner_bound I part deg euler ho _⟩

end ConvexOrthogonal.Plane.Report
