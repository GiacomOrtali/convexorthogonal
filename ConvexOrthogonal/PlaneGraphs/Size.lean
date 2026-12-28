import ConvexOrthogonal.Preliminaries.RotationSystem
import ConvexOrthogonal.PlaneGraphs.Subdivision

/-! §3.4 Counting nodes, arcs and bounding numerical data of de:11.
Counts are for G* before the artificial arcs. -/
namespace ConvexOrthogonal

namespace Layout
variable {D : Type} (L : Layout D)
def corners : Nat := L.vertices.flatten.length
def nodes : Nat := L.vertices.length + L.corners + L.faces.length
def reverseCount (l : List D) : Nat := if l.length = 2 then 2 else 0
def arcs : Nat := 3 * L.corners + (L.vertices.map reverseCount).sum
def gamma : Nat := 2 * L.virtual.length
def positiveSupply : Nat := 4 + (L.vertices.map (fun v => 2 * v.length - 4)).sum

private theorem estimates (vs : List (List D)) :
    (vs.map reverseCount).sum ≤ vs.flatten.length ∧
    (vs.map (fun v => 2 * v.length - 4)).sum ≤ 2 * vs.flatten.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, reverseCount]
    split <;> omega

theorem data_bounds : L.arcs ≤ 4 * L.corners ∧ L.positiveSupply ≤ 4 + 2 * L.corners := by
  have := estimates L.vertices
  unfold arcs positiveSupply corners
  omega
end Layout

namespace Plane
variable {E : Type} {G : Plane E}

theorem darts_length (es : List E) : (darts es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (darts es).length + 1 + 1 = _
    rw [List.length_cons]; omega

private theorem total_length {D : Type} (vs : List (List D)) :
    (vs.map List.length).sum = vs.flatten.length := by
  induction vs <;> simp_all

theorem Partitions.handshake (h : G.Partitions) :
    (G.vertices.map List.length).sum = 2*G.edges.length := by
  rw [total_length,h.vertices.length_eq,darts_length]

theorem Partitions.max_edges (h : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    G.edges.length ≤ 2 * G.vertices.length := by
  have le (ls : List (List (Dart E))) (hl : ∀ l ∈ ls, l.length ≤ 4) :
      ls.flatten.length ≤ 4 * ls.length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have := hl l (by simp)
      specialize ih (fun x hx => hl x (by simp [hx]))
      rw [List.flatten_cons,List.length_append,List.length_cons]
      omega
  have := le _ deg
  rw [h.vertices.length_eq,darts_length] at this
  omega

variable [DecidableEq E]

theorem virtual_count (G : Plane E) : G.subdivision.virtual.length ≤ 5 * G.edges.length := by
  unfold subdivision
  generalize G.edges = es
  induction es with
  | nil => simp
  | cons e es ih =>
    have : G.slots e ≤ 5 := by unfold slots; split <;> decide
    simp only [List.flatMap_cons, List.length_append, List.length_map, positions,
      List.length_range, List.length_cons] at *
    omega

private theorem pair_length {D : Type} (vs : List (D × D)) :
    ((vs.map (fun x => [x.1,x.2])).flatten).length = 2*vs.length := by
  induction vs <;> simp_all <;> omega

theorem corner_count (h : G.Partitions) :
    G.subdivision.corners = 2 * G.edges.length + 2 * G.subdivision.virtual.length := by
  unfold Layout.corners Layout.vertices
  rw [List.flatten_append, List.length_append, pair_length]
  have hr : G.subdivision.real.flatten.length = G.vertices.flatten.length := by
    simp [subdivision, ← List.map_flatten]
  rw [hr,h.vertices.length_eq,darts_length]

/-- Linear bounds with explicit constants from maximum degree and Euler.
The additive two in the face count is retained for the small cases. -/
theorem network_size (h : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    let n := G.vertices.length
    G.subdivision.nodes ≤ 37*n + 2 ∧ G.subdivision.arcs ≤ 96*n ∧
    G.subdivision.gamma ≤ 20*n ∧ G.subdivision.positiveSupply ≤ 48*n + 4 := by
  have he := h.max_edges deg
  have hv := G.virtual_count
  have hc := corner_count h
  have hd := G.subdivision.data_bounds
  have hn : G.subdivision.vertices.length = G.vertices.length + G.subdivision.virtual.length := by
    simp [Layout.vertices,subdivision]
  have hf : G.subdivision.faces.length = G.inner.length + 1 := by
    simp [Layout.faces,subdivision]
  simp only [Layout.nodes, Layout.gamma]
  omega

end Plane
end ConvexOrthogonal
