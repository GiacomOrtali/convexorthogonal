import ConvexOrthogonal.PlaneGraphs.NetworkEquivalence
import ConvexOrthogonal.PlaneGraphs.Correctness

/-!
# Solving the fixed-embedding problem (§3.4, `th:1`)

End-to-end combinatorial correctness for the indexed subdivision and
any connected bidirected artificial network. Existence of an integral
optimum is mathematical, independent of the claimed running times.
-/

namespace ConvexOrthogonal.Plane
open Flow
variable {E V C F : Type} [DecidableEq E] {G : Plane E}
variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]
variable (I : G.subdivision.Index V C F)

theorem indexed_optimal (hi : G.Incidences) {g}
    (h : I.net.Optimal I.cap I.supply g) :
    ∃ a, G.subdivision.Feasible a ∧ G.Convex (G.decode a) ∧
      I.net.value (lift g) = (G.cost (G.decode a) : ℝ) ∧
      ∀ s, G.Convex s → G.cost (G.decode a) ≤ G.cost s := by
  obtain ⟨a,ha,eq,best⟩ := I.project_optimal h
  obtain ⟨ok,cost,minimum⟩ := th_1_optimal hi ha best
  exact ⟨a,ha,ok,by rw [eq, ← cost]; simp,minimum⟩

variable [Fintype V] [Fintype F]

theorem indexed_feasible_iff (hi : G.Incidences) :
    (∃ g, I.net.RealFeasible I.cap I.supply g) ↔ ∃ s, G.Convex s := by
  rw [← th_1_feasible hi]
  constructor
  · intro h
    obtain ⟨_, _, opt, _⟩ := Network.integral_optimum h
    obtain ⟨a,ok,_⟩ := I.project_optimal opt
    exact ⟨a,ok⟩
  · rintro ⟨a,ha⟩
    obtain ⟨_,_,h⟩ := (I.feasible_iff a).mp ha
    exact ⟨_,h.real⟩

/-- Every integral optimum of the augmented network leads to the
correct decision and, when feasible, to a bend-minimum representation. -/
theorem th_1_augmented {A : Type} [Fintype A]
    {H : Network (Layout.Index.Node V C F) A} (hi : G.Incidences)
    (conn : H.Connected) (bal : ∑ x, I.supply x = 0)
    (price : ∀ e, H.cost e = I.net.gamma I.cap + 1) :
    let B := Network.excess I.supply
    (∃ f g, I.net.AugOptimal H I.cap B I.supply f g) ∧
      ∀ f g, I.net.AugOptimal H I.cap B I.supply f g →
        ((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a ∧ G.Convex (G.decode a) ∧
          I.net.value (lift f) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, G.Convex s → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ s, G.Convex s) := by
  obtain ⟨existsOpt, decision⟩ := Network.augmented_decision I.net conn bal le_rfl
    I.nonnegative_capacity I.nonnegative_cost (fun _ => le_rfl) price
  refine ⟨existsOpt, ?_⟩
  intro f g h
  rcases decision f g h with ⟨none,opt⟩ | ⟨used,no⟩
  · exact .inl ⟨none, indexed_optimal I hi opt⟩
  · exact .inr ⟨used, mt (indexed_feasible_iff I hi).mpr no⟩

end ConvexOrthogonal.Plane
