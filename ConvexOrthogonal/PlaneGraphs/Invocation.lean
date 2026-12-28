import ConvexOrthogonal.PlaneGraphs.Operations

/-!
# One call on the actual solver input (§3.4, `th:1`)

This theorem links the returned solver flow, the circulation output,
the original angular network and the bend optimum. The artificial
test examines the returned integer flow on the first half of each
subdivided arc.
-/
namespace ConvexOrthogonal.Plane
open Flow External
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices) (T : I.net.Spanning G.treeRoot)

noncomputable def job : Request :=
  (I.net.combine (T.artificial (I.net.gamma I.cap + 1))).request
    (Sum.elim I.cap (fun _ => Network.excess I.supply)) I.supply

noncomputable def result (S : Solver) (K : Rounder) : G.ArcIx ⊕ G.TreeIx → ℤ :=
  (I.net.combine (T.artificial (I.net.gamma I.cap + 1))).answer
    (Sum.elim I.cap (fun _ => Network.excess I.supply)) I.supply S K

theorem job_spec (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    (job I T).Input ∧ (job I T).net.Spherical ∧ (job I T).Size G.vertices.length := by
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  have pos := vertices_positive part ho
  have enough : 2 ≤ Fintype.card (Layout.Index.Nodes G.subdivision) :=
    le_trans (Nat.succ_le_succ pos) (smaller_than_nodes G)
  have bal := part.supply I ho euler
  obtain ⟨simple,plane⟩ := simple_spherical I part rot conn faces_ne degree orient euler T
    (I.net.gamma I.cap + 1)
  obtain ⟨nodes,arcs,_⟩ := tree_size I part deg ho euler
  have ha : Fintype.card (G.ArcIx ⊕ G.TreeIx) ≤ 170 * G.vertices.length + 2 := by
    rwa [Fintype.card_sum]
  exact ⟨Network.tree_request T enough bal I.nonnegative_capacity simple
    (solver_data I part deg ho euler T).2,plane,Network.request_size _ _ _ pos nodes ha⟩

theorem th_1_invocation (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.net.Spanning G.treeRoot,
      let P := job I T
      P.Input ∧ P.net.Spherical ∧ P.Size G.vertices.length ∧
      ∀ (S : Solver) (K : Rounder), P.Exact (S.output P) → KangPayor K →
        let w := result I T S K
        ((∀ e, w (.inr e) = 0) ∧ ∃ a, G.subdivision.Feasible a ∧ G.Convex (G.decode a) ∧
          I.net.value (lift (w ∘ Sum.inl)) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, G.Convex s → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, w (.inr e) ≠ 0) ∧ ¬∃ s, G.Convex s) := by
  obtain ⟨I,T,_,decision⟩ := th_1_tree part rot conn faces_ne degree orient euler
  obtain ⟨input,plane,sz⟩ := job_spec I T part rot conn faces_ne degree deg orient euler
  refine ⟨I,T,input,plane,sz,?_⟩
  intro S K ok hk
  exact decision _ _ (Network.tree_answer T S K I.cap I.supply hk input ok)

end ConvexOrthogonal.Plane
