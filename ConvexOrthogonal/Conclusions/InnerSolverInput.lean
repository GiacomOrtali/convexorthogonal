import ConvexOrthogonal.Conclusions.InnerSimple
import ConvexOrthogonal.PlaneGraphs.SolverInput

/-! §6. The contracted graph also meets the integer-data bounds. -/
namespace ConvexOrthogonal.Plane
open Flow
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

theorem inner_unit_data (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    I.innerNet.SmallData I.innerCap I.innerSupply 4 := by
  have h := unit_data I deg
  refine ⟨fun a => h.1 a.val,?_⟩
  rintro (v|c|q)
  · exact h.2 (Layout.Index.vertex v)
  · exact show |(0 : ℤ)| ≤ (4 : ℤ) by decide
  · exact h.2 (Layout.Index.collector q)

theorem inner_solver_data (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (hne : G.outer ≠ []) (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (T : I.innerNet.Spanning (innerRoot I)) :
    let M := I.innerNet.combine (T.artificial (I.innerNet.gamma I.innerCap + 1))
    let U := Sum.elim I.innerCap (fun _ => Network.excess I.innerSupply)
    let m := Fintype.card (I.InnerArc ⊕ InnerTreeIx I)
    M.SmallData U I.innerSupply (48*m+4) ∧
      M.subdivide.SmallData (Network.duplicate U) (Network.zeroExtend _ I.innerSupply) (48*(2*m)+4) := by
  obtain ⟨_,_,price,cap⟩ := inner_tree_size I part deg hne euler
  exact ((inner_unit_data I deg).mono (Nat.le_add_left _ _)).solver_sizes T cap price
    ⟨_,I.inner_gamma.trans I.gamma_eq⟩ (smaller_than_nodes G)

end ConvexOrthogonal.Plane
