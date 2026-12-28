import ConvexOrthogonal.PlaneGraphs.Arcs
import ConvexOrthogonal.PlaneGraphs.Angular

/-!
# The fixed-embedding network (§§3.2 and 3.3, `de:11`, `le:12`)

Input: the corner incidences of the **already subdivided** graph G*.
There is a single corner identifier for the angular and face equations.
Every face list is in boundary traversal order with that face on the right.

The equivalence is purely combinatorial. No geometric realization or
topological subdivision fact is built into the network predicates.
-/

namespace ConvexOrthogonal

universe u

/-- Local vertex and face lists of G*. Virtual vertices have degree two.
The same corner appears in a vertex list and in a face list. -/
structure Layout (D : Type u) where
  real : List (List D)
  virtual : List (D × D)
  inner : List (List D)
  outer : List D

namespace Layout

variable {D : Type u}

def vertices (G : Layout D) : List (List D) :=
  G.real ++ G.virtual.map (fun v => [v.1, v.2])

def faces (G : Layout D) : List (PathType × List D) :=
  (.O, G.outer) :: G.inner.map (fun l => (.I, l))

def HasMinDegree (G : Layout D) : Prop :=
  ∀ l ∈ G.real, 2 ≤ l.length

/-- For every corner encountered along a face there is also an angular
incidence. The proof does not need planarity or uniqueness. -/
def Covered (G : Layout D) : Prop :=
  ∀ q ∈ G.faces, ∀ d ∈ q.2, ∃ l ∈ G.vertices, d ∈ l

/-- Local sector-size and convex face tests for a bend-free assignment
on G*. On the outer face the rotation target is -4 and the default
test is noTT. Section 6 disables just this last test. -/
def Sectors (G : Layout D) (r : D → Option Letter) (outerTest : Bool := true) : Prop :=
  (∀ l ∈ G.vertices, SectorSum l r) ∧
  (∀ q ∈ G.faces, q.1.faceWord (strip (q.2.map r)) outerTest)

/-- The angular arcs are explicit. The remaining arcs are local to
one face and have zero cost. Their flows are existentially quantified
in `FaceArcs.Balance`, using the actual net inflow at each corner. -/
def Feasible (G : Layout D) (f : D → Angular) (outerTest : Bool := true) : Prop :=
  (∀ l ∈ G.vertices, Angular.Balanced l f) ∧
  (∀ q ∈ G.faces, FaceArcs.Balance q.1 (q.2.map (Angular.net ∘ f)) outerTest)

/-- Number of nonflat virtual vertices. -/
def bends (G : Layout D) (r : D → Option Letter) : Int :=
  (G.virtual.map (fun v => virtualBends [v.1, v.2] r)).sum

/-- Only reverse angular arcs at virtual vertices have positive cost. -/
def cost (G : Layout D) (f : D → Angular) : Int :=
  (G.virtual.map (fun v => Angular.cost [v.1, v.2] f)).sum

variable {G : Layout D} {r : D → Option Letter} {f : D → Angular}

private theorem virtual_mem {v : D × D} (h : v ∈ G.virtual) :
    [v.1, v.2] ∈ G.vertices :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩)

private theorem min_degree (hd : G.HasMinDegree) {l : List D} (h : l ∈ G.vertices) :
    2 ≤ l.length := by
  rcases List.mem_append.mp h with hr | hv
  · exact hd _ hr
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.le_refl _

private theorem sum_bound {α : Type u} (l : List α) (a b : α → Int)
    (h : ∀ x ∈ l, a x ≤ b x) : (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Decoding the net angular flows gives valid sectors, and a pair of
canceling flows never makes a bend cost more than the original flow. -/
theorem sound {outerTest : Bool} (hc : G.Covered) (h : G.Feasible f outerTest) :
    G.Sectors (Angular.decode ∘ f) outerTest ∧ G.bends (Angular.decode ∘ f) ≤ G.cost f := by
  refine ⟨⟨fun l hl => Angular.sound (h.1 l hl), ?_⟩, ?_⟩
  · intro q hq
    apply (FaceArcs.balance_iff q.1 (q.2.map (Angular.decode ∘ f)) outerTest).mp
    rw [List.map_map]
    have eq : q.2.map (entryRot ∘ (Angular.decode ∘ f)) = q.2.map (Angular.net ∘ f) := by
      apply List.map_congr_left
      intro d hd
      obtain ⟨l, hl, hdl⟩ := hc q hq d hd
      exact ((h.1 l hl).1 d hdl).entryRot_decode
    rw [eq]
    exact h.2 q hq
  · apply sum_bound
    intro v hv
    exact Angular.cost_bound rfl (h.1 _ (virtual_mem hv))

/-- Encoding the sector rotations canonically yields a feasible flow
paying exactly once per nonflat virtual vertex. -/
theorem complete {outerTest : Bool} (hd : G.HasMinDegree) (h : G.Sectors r outerTest) :
    G.Feasible (Angular.encode ∘ r) outerTest ∧ G.cost (Angular.encode ∘ r) = G.bends r := by
  refine ⟨⟨fun l hl => Angular.complete (min_degree hd hl) (h.1 l hl), ?_⟩, ?_⟩
  · intro q hq
    have eq : q.2.map (Angular.net ∘ (Angular.encode ∘ r)) = (q.2.map r).map entryRot := by
      rw [List.map_map]
      exact List.map_congr_left (fun d _ => Angular.net_encode (r d))
    rw [eq]
    exact (FaceArcs.balance_iff _ _ outerTest).mpr (h.2 q hq)
  · unfold cost bends
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    exact Angular.cost_eq rfl (h.1 _ (virtual_mem hv))

theorem feasible_iff (hc : G.Covered) (hd : G.HasMinDegree) (outerTest : Bool := true) :
    (∃ f, G.Feasible f outerTest) ↔ ∃ r, G.Sectors r outerTest := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, (sound hc hf).1⟩
  · rintro ⟨r, hr⟩
    exact ⟨_, (complete hd hr).1⟩

/-- Optimality is separate from feasibility. This compares the two
optimization problems on G* without a solver or a running-time claim. -/
theorem optimal_iff (hc : G.Covered) (hd : G.HasMinDegree) (k : Int)
    (outerTest : Bool := true) :
    (∃ f, G.Feasible f outerTest ∧ G.cost f = k ∧ ∀ g, G.Feasible g outerTest → k ≤ G.cost g) ↔
    (∃ r, G.Sectors r outerTest ∧ G.bends r = k ∧ ∀ s, G.Sectors s outerTest → k ≤ G.bends s) := by
  constructor
  · rintro ⟨f, hf, he, best⟩
    have lb (s) (hs : G.Sectors s outerTest) : k ≤ G.bends s := by
      obtain ⟨hg, eq⟩ := complete hd hs
      rw [← eq]
      exact best _ hg
    obtain ⟨hr, le⟩ := sound hc hf
    have := lb _ hr
    exact ⟨_, hr, by omega, lb⟩
  · rintro ⟨r, hr, he, best⟩
    obtain ⟨hf, eq⟩ := complete hd hr
    refine ⟨_, hf, eq.trans he, ?_⟩
    intro g hg
    obtain ⟨hs, le⟩ := sound hc hg
    exact Int.le_trans (best _ hs) le

end Layout
end ConvexOrthogonal
