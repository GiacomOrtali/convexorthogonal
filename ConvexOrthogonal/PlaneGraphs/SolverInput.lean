import ConvexOrthogonal.PlaneGraphs.SimplePlanarity

/-!
# Integral data measured in solver input size (§3.4)

The flow API allows real costs. To use integer-data solvers, exhibit
an actual natural-number price for every arc and bound it, the capacity
and each absolute supply in terms of the number of input arcs.
-/
namespace ConvexOrthogonal
open Flow

namespace Flow.Network
variable {V A : Type} (N : Network V A)

def SmallData (u : A → ℤ) (b : V → ℤ) (k : ℕ) :=
  (∀ a, 0 ≤ u a ∧ u a ≤ (k : ℤ) ∧ ∃ c : ℕ, N.cost a = (c : ℝ) ∧ c ≤ k) ∧
  (∀ x, |b x| ≤ (k : ℤ))

variable {N} {u : A → ℤ} {b : V → ℤ} {k l : ℕ}

theorem SmallData.mono (h : N.SmallData u b k) (hle : k ≤ l) : N.SmallData u b l := by
  constructor
  · intro a
    obtain ⟨hl,hu,c,hc,hk⟩ := h.1 a
    exact ⟨hl,by omega,c,hc,by omega⟩
  · intro x
    have := h.2 x
    omega

theorem SmallData.split (h : N.SmallData u b k) :
    N.subdivide.SmallData (duplicate u) (zeroExtend A b) k := by
  constructor
  · rintro (a|a)
    · exact h.1 a
    · exact ⟨(h.1 a).1,(h.1 a).2.1,0,by simp [subdivide],Nat.zero_le _⟩
  · rintro (v|a)
    · exact h.2 v
    · simp [zeroExtend]

variable [Fintype V] [DecidableEq V] [Fintype A]

omit [DecidableEq V] in
theorem SmallData.augment (h : N.SmallData u b k)
    {r} (T : N.Spanning r) (cap : excess b ≤ (k : ℤ))
    (price : N.gamma u + 1 ≤ (k : ℝ)) (integral : ∃ c : ℕ, N.gamma u = (c : ℝ)) :
    (N.combine (T.artificial (N.gamma u + 1))).SmallData
      (Sum.elim u (fun _ => excess b)) b k := by
  refine ⟨?_,h.2⟩
  rintro (a|e)
  · exact h.1 a
  · obtain ⟨c,hc⟩ := integral
    have hn : 0 ≤ excess b := Finset.sum_nonneg fun _ _ => le_max_right _ _
    rw [hc] at price
    refine ⟨hn,cap,c+1,?_,by exact_mod_cast price⟩
    change N.gamma u + 1 = _
    simp [hc]

omit [Fintype A] in
theorem tree_arcs_lower (r : V) {n : ℕ} (size : n < Fintype.card V) :
    n ≤ Fintype.card ({x // x ≠ r} ⊕ {x // x ≠ r}) := by
  rw [Spanning.count]
  omega

theorem SmallData.solver_sizes (h : N.SmallData u b (48*k+4))
    {r} (T : N.Spanning r) (cap : excess b ≤ (48 * (k : ℤ) + 4))
    (price : N.gamma u + 1 ≤ 20 * (k : ℝ) + 1) (integral : ∃ c : ℕ, N.gamma u = (c : ℝ))
    (size : k < Fintype.card V) :
    let M := N.combine (T.artificial (N.gamma u + 1))
    let U := Sum.elim u (fun _ => excess b)
    let m := Fintype.card (A ⊕ ({x // x ≠ r} ⊕ {x // x ≠ r}))
    M.SmallData U b (48*m+4) ∧
      M.subdivide.SmallData (duplicate U) (zeroExtend _ b) (48*(2*m)+4) := by
  have hprice : N.gamma u + 1 ≤ ((48*k+4 : ℕ) : ℝ) := by
    simp
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have aug := h.augment T (by simpa using cap) hprice integral
  have low := tree_arcs_lower r size
  dsimp only
  rw [Fintype.card_sum]
  exact ⟨aug.mono (by omega),aug.split.mono (by omega)⟩

end Flow.Network

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

theorem degree_bound (deg : ∀ l ∈ G.vertices, l.length ≤ 4) (v) :
    (I.corners v).length ≤ 4 := by
  have hm := (I.vertex_lists _).mpr ⟨v,rfl⟩
  rw [← List.length_map (f := I.name)]
  rcases List.mem_append.mp hm with hr | ht
  · obtain ⟨l,hl,e⟩ := List.mem_map.mp hr
    rw [← e,List.length_map]
    exact deg l hl
  · obtain ⟨p,_,e⟩ := List.mem_map.mp ht
    rw [← e]
    exact show 2 ≤ 4 by decide

theorem supply_bound (deg : ∀ l ∈ G.vertices, l.length ≤ 4) (x) : |I.supply x| ≤ 4 := by
  rcases x with v | c | q
  · have := degree_bound I deg v
    change |2 * ((I.corners v).length : ℤ) - 4| ≤ 4
    rw [abs_le]
    omega
  · exact show |(0 : ℤ)| ≤ 4 by decide
  · change |-(I.kind q).signed 4| ≤ 4
    cases I.kind q <;> decide

theorem unit_data (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    I.net.SmallData I.cap I.supply 4 := by
  refine ⟨?_,supply_bound I deg⟩
  intro a
  obtain ⟨hu,hc⟩ := I.arc_data a
  refine ⟨I.nonnegative_capacity _,by omega,?_⟩
  rcases hc with h|h
  · exact ⟨0,by simpa using h,by decide⟩
  · exact ⟨1,by simpa using h,by decide⟩

theorem smaller_than_nodes (G : Plane E) {C : Type} [Fintype C] :
    G.vertices.length < Fintype.card
      (Layout.Index.Node G.subdivision.VertexIx C G.subdivision.FaceIx) := by
  have hn : G.subdivision.vertices.length =
      G.vertices.length + G.subdivision.virtual.length := by simp [Layout.vertices,subdivision]
  have hf : G.subdivision.faces.length = G.inner.length + 1 := by simp [Layout.faces,subdivision]
  simp only [Layout.Index.Node,Layout.VertexIx,Layout.FaceIx,Fintype.card_sum,Fintype.card_fin]
  omega

theorem solver_data (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (hne : G.outer ≠ []) (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (T : I.net.Spanning G.treeRoot) :
    let M := I.net.combine (T.artificial (I.net.gamma I.cap + 1))
    let U := Sum.elim I.cap (fun _ => Network.excess I.supply)
    let m := Fintype.card (G.ArcIx ⊕ G.TreeIx)
    M.SmallData U I.supply (48*m+4) ∧
      M.subdivide.SmallData (Network.duplicate U) (Network.zeroExtend _ I.supply) (48*(2*m)+4) := by
  obtain ⟨_,_,price,cap⟩ := tree_size I part deg hne euler
  exact ((unit_data I deg).mono (Nat.le_add_left _ _)).solver_sizes T cap price
    ⟨_,I.gamma_eq⟩ (smaller_than_nodes G)

end Plane
end ConvexOrthogonal
