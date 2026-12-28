import ConvexOrthogonal.Conclusions.InnerSolverInput
import ConvexOrthogonal.PlaneGraphs.Invocation

/-! §6. Solver and rounder outputs for `th:internal-faces-fixed`. -/
namespace ConvexOrthogonal.Plane
open Flow External
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices) (T : I.innerNet.Spanning (innerRoot I))

noncomputable def innerJob : Request :=
  (I.innerNet.combine (T.artificial (I.innerNet.gamma I.innerCap + 1))).request
    (Sum.elim I.innerCap (fun _ => Network.excess I.innerSupply)) I.innerSupply

noncomputable def innerResult (S : Solver) (K : Rounder) : I.InnerArc ⊕ InnerTreeIx I → ℤ :=
  (I.innerNet.combine (T.artificial (I.innerNet.gamma I.innerCap + 1))).answer
    (Sum.elim I.innerCap (fun _ => Network.excess I.innerSupply)) I.innerSupply S K

theorem inner_job_spec (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    (innerJob I T).Input ∧ (innerJob I T).net.Spherical ∧
      (innerJob I T).Size G.vertices.length := by
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  have pos := vertices_positive part ho
  have enough : 2 ≤ Fintype.card I.InnerNode :=
    le_trans (Nat.succ_le_succ pos) (smaller_than_nodes G)
  have bal := I.inner_balanced (part.supply I ho euler)
  obtain ⟨simple,plane⟩ := inner_simple_spherical I part rot conn faces_ne degree orient euler T
    (I.innerNet.gamma I.innerCap + 1)
  obtain ⟨nodes,arcs,_⟩ := inner_tree_size I part deg ho euler
  have ha : Fintype.card (I.InnerArc ⊕ InnerTreeIx I) ≤ 170 * G.vertices.length + 2 := by
    rwa [Fintype.card_sum]
  have hu (e) : 0 ≤ I.innerCap e := I.nonnegative_capacity e.val
  exact ⟨Network.tree_request T enough bal hu simple
    (inner_solver_data I part deg ho euler T).2,plane,Network.request_size _ _ _ pos nodes ha⟩

theorem th_internal_invocation (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.innerNet.Spanning (innerRoot I),
      let P := innerJob I T
      P.Input ∧ P.net.Spherical ∧ P.Size G.vertices.length ∧
      ∀ (S : Solver) (K : Rounder), P.Exact (S.output P) → KangPayor K →
        let w := innerResult I T S K
        ((∀ e, w (.inr e) = 0) ∧ ∃ a, G.subdivision.Feasible a false ∧ G.Convex (G.decode a) false ∧
          I.innerNet.value (lift (w ∘ Sum.inl)) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, G.Convex s false → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, w (.inr e) ≠ 0) ∧ ¬∃ s, G.Convex s false) := by
  obtain ⟨I,T,_,decision⟩ := th_internal_tree part rot conn faces_ne degree orient euler
  obtain ⟨input,plane,sz⟩ := inner_job_spec I T part rot conn faces_ne degree deg orient euler
  refine ⟨I,T,input,plane,sz,?_⟩
  intro S K ok hk
  exact decision _ _ (Network.tree_answer T S K I.innerCap I.innerSupply hk input ok)

end ConvexOrthogonal.Plane
