import ConvexOrthogonal.PlaneGraphs.ReadTree
import ConvexOrthogonal.PlaneGraphs.ReadAngles
import ConvexOrthogonal.PlaneGraphs.WriteShape

/-! §§3.4 and 6. The output tape or a negative answer, with the
charges of the actual scans on the integral solver output. -/
namespace ConvexOrthogonal.Plane.Report
open Layout.Index
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices)

def finish (p : ℕ × Bool) (a : G.subdivision.CornerIx → Angular) : ℕ × Option (Output E) :=
  if p.2 then
    let x := I.loadAngles a (List.finRange _)
    let o := write G x.2
    (p.1 + x.1 + o.1, some o.2)
  else (p.1,none)

def read (w : G.ArcIx ⊕ G.TreeIx → ℤ) :=
  finish I (test G.treeRoot (w ∘ Sum.inr) id (nodes G)) (angles (w ∘ Sum.inl))

def readInner (w : I.InnerArc ⊕ InnerTreeIx I → ℤ) :=
  finish I (test (innerRoot I) (w ∘ Sum.inr) I.identify (nodes G))
    (I.innerAngles (w ∘ Sum.inl))

def Correct (G : Plane E) (outer : Bool) (value : ℝ) (o : Option (Output E)) : Prop :=
  (o = none ∧ ¬∃ s, G.Convex s outer) ∨
  ∃ a, G.subdivision.Feasible a outer ∧ G.Convex (G.decode a) outer ∧
    o = some (describe G (G.decode a)) ∧ value = (G.cost (G.decode a) : ℝ) ∧
    ∀ s, G.Convex s outer → G.cost (G.decode a) ≤ G.cost s

theorem success {p : ℕ × Bool} (yes : p.2 = true) (hi : G.Incidences)
    (a : G.subdivision.CornerIx → Angular) {outer : Bool} {v : ℝ}
    (h : let b := (I.loadAngles a (List.finRange _)).2
         G.subdivision.Feasible b outer ∧ v = (G.subdivision.cost b : ℝ) ∧
         ∀ b', G.subdivision.Feasible b' outer → G.subdivision.cost b ≤ G.subdivision.cost b') :
    Correct G outer v (finish I p a).2 := by
  let b := (I.loadAngles a (List.finRange _)).2
  obtain ⟨ok,cost,best⟩ := th_1_optimal_for hi h.1 h.2.2
  refine .inr ⟨b,h.1,ok,?_,?_,best⟩
  · simp only [finish,yes,ite_true,written,b]
  · rw [h.2.1,← cost]; simp [b]

theorem failure {p : ℕ × Bool} (no : ¬p.2 = true)
    (a : G.subdivision.CornerIx → Angular) {outer : Bool} {v : ℝ}
    (infeasible : ¬∃ s, G.Convex s outer) :
    Correct G outer v (finish I p a).2 :=
  .inl ⟨by simp only [finish,ite_eq_right no],infeasible⟩

theorem finish_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hne : G.outer ≠ []) (p : ℕ × Bool) (a : G.subdivision.CornerIx → Angular)
    (hp : p.1 = 8 * G.subdivision.nodes) :
    (finish I p a).1 ≤ 450 * G.vertices.length := by
  have n := (network_size part deg euler).1
  have e := part.max_edges deg
  have pos := vertices_positive part hne
  have c := corner_count part
  have v := G.virtual_count
  have w := write_bound part (I.loadAngles a (List.finRange _)).2
  unfold Layout.corners at c
  unfold finish
  split
  · simp only [load_count,List.length_finRange]
    omega
  · simp only
    omega

theorem read_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hne : G.outer ≠ []) (w : G.ArcIx ⊕ G.TreeIx → ℤ) :
    (read I w).1 ≤ 450 * G.vertices.length :=
  finish_bound I part deg euler hne _ _ (by rw [test_cost,nodes_length])

theorem inner_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hne : G.outer ≠ []) (w : I.InnerArc ⊕ InnerTreeIx I → ℤ) :
    (readInner I w).1 ≤ 450 * G.vertices.length :=
  finish_bound I part deg euler hne _ _ (by rw [test_cost,nodes_length])

end ConvexOrthogonal.Plane.Report
