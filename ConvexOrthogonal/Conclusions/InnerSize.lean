import ConvexOrthogonal.Conclusions.InnerSolver

/-!
# Parameters of the contracted instance (§6)

The contraction removes only zero-supply corners and zero-price arcs.
Consequently the price and capacity of an artificial arc stay the same.
-/
namespace ConvexOrthogonal
open Flow

namespace Layout.Index
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)
variable [DecidableEq C] [Fintype C]

theorem inner_gamma : I.innerNet.gamma I.innerCap = I.net.gamma I.cap :=
  I.inner_value I.cap

omit [DecidableEq C] in
theorem inner_arcs : Fintype.card I.InnerArc ≤ Fintype.card (Arc C) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

variable [Fintype V] [Fintype F]

omit [DecidableEq C] in
theorem inner_nodes : Fintype.card I.InnerNode ≤ Fintype.card (Node V C F) :=
  Fintype.card_le_of_surjective _ I.identify_onto

omit [DecidableEq C] in
theorem inner_excess : Network.excess I.innerSupply = Network.excess I.supply := by
  simp [Network.excess,innerSupply,supply,vertex,collector,Fintype.sum_sum_type]

end Layout.Index

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

abbrev InnerTreeIx :=
  {x // x ≠ innerRoot I} ⊕ {x // x ≠ innerRoot I}

theorem inner_tree_size (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (hne : G.outer ≠ []) (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    let n := G.vertices.length
    Fintype.card I.InnerNode ≤ 37*n + 2 ∧
    Fintype.card I.InnerArc + Fintype.card (InnerTreeIx I) ≤ 170*n + 2 ∧
    I.innerNet.gamma I.innerCap + 1 ≤ 20 * (n : ℝ) + 1 ∧
    Network.excess I.innerSupply ≤ 48 * (n : ℤ) + 4 := by
  obtain ⟨n,a,c,b⟩ := tree_size I part deg hne euler
  rw [I.inner_gamma,I.inner_excess]
  refine ⟨le_trans I.inner_nodes n,?_,c,b⟩
  apply le_trans _ a
  apply Nat.add_le_add I.inner_arcs
  have hi : Fintype.card (InnerTreeIx I) = 2 * (Fintype.card I.InnerNode - 1) :=
    Network.Spanning.count (innerRoot I)
  have hn : Fintype.card I.InnerNode ≤ G.subdivision.nodes :=
    I.inner_nodes.trans_eq (node_count G)
  rw [hi,G.tree_count]
  omega

theorem inner_arc_data (e : I.InnerArc) :
    (I.innerCap e = 0 ∨ I.innerCap e = 1) ∧ (I.innerNet.cost e = 0 ∨ I.innerNet.cost e = 1) :=
  I.arc_data e.val

end Plane
end ConvexOrthogonal
