import ConvexOrthogonal.PlaneGraphs.Runtime

/-!
# Calling the external solvers on the simple instance (§§3.4 and 6)
-/
namespace ConvexOrthogonal.Flow.Network
open External
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  (N : Network V A) (u : A → ℤ) (b : V → ℤ)

def request : Request where
  V := V ⊕ A
  A := A ⊕ A
  net := N.subdivide
  cap := duplicate u
  supply := zeroExtend A b

theorem request_n : (N.request u b).n = Fintype.card V + Fintype.card A := Fintype.card_sum
theorem request_m : (N.request u b).m = 2 * Fintype.card A := by
  change Fintype.card (A ⊕ A) = _
  rw [Fintype.card_sum,two_mul]

theorem request_input (size : 0 < Fintype.card V) (many : Fintype.card V ≤ Fintype.card A)
    (simple : N.subdivide.Simple)
    (data : N.subdivide.SmallData (duplicate u) (zeroExtend A b) (48*(2*Fintype.card A)+4))
    (feas : ∃ f, N.RealFeasible u b f) : (N.request u b).Input := by
  obtain ⟨f,h⟩ := feas
  rw [Request.Input,request_n,request_m]
  exact ⟨by omega,by omega,by omega,simple,data,⟨duplicate f,(subdivide_real f).mpr h⟩⟩

theorem request_size {n : ℕ} (pos : 0 < n) (hv : Fintype.card V ≤ 37*n + 2)
    (ha : Fintype.card A ≤ 170*n + 2) : (N.request u b).Size n := by
  refine ⟨pos,?_,?_⟩
  · rw [request_n]
    omega
  · rw [request_m]
    omega

def answer (S : Solver) (K : Rounder) : A → ℤ := (N.request u b).solution S K ∘ Sum.inl

theorem answer_optimal (S : Solver) (K : Rounder) (input : (N.request u b).Input)
    (solved : (N.request u b).Exact (S.output (N.request u b))) (hk : KangPayor K) :
    N.Optimal u b (N.answer u b S K) :=
  recover_integral (Request.correct _ S K input solved hk)

variable {N u b} {r : V}

theorem tree_request (T : N.Spanning r)
    (size : 2 ≤ Fintype.card V)
    (bal : ∑ x, b x = 0) (hu : ∀ a, 0 ≤ u a)
    (simple : (N.combine (T.artificial (N.gamma u + 1))).subdivide.Simple)
    (data : (N.combine (T.artificial (N.gamma u + 1))).subdivide.SmallData
      (duplicate (Sum.elim u (fun _ => excess b))) (zeroExtend _ b)
      (48*(2*Fintype.card (A ⊕ ({x // x ≠ r} ⊕ {x // x ≠ r})))+4)) :
    ((N.combine (T.artificial (N.gamma u + 1))).request
      (Sum.elim u (fun _ => excess b)) b).Input := by
  have many : Fintype.card V ≤ Fintype.card (A ⊕ ({x // x ≠ r} ⊕ {x // x ≠ r})) := by
    rw [Fintype.card_sum,Spanning.count]
    omega
  obtain ⟨g,hg⟩ := augmented_feasible (T.connected (N.gamma u + 1)) bal le_rfl hu
  exact request_input _ _ _ (by omega) many simple data ⟨_,(augmented_iff.mp hg).real⟩

theorem tree_answer (T : N.Spanning r) (S : Solver) (K : Rounder)
    (u : A → ℤ) (b : V → ℤ) (hk : KangPayor K) :
    let H := T.artificial (N.gamma u + 1)
    let M := N.combine H
    let U := Sum.elim u (fun _ => excess b)
    let P := M.request U b
    let w := M.answer U b S K
    P.Input → P.Exact (S.output P) →
      N.AugOptimal H u (excess b) b (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  intro H M U P w input solved
  have opt : M.Optimal U b w := answer_optimal M U b S K input solved hk
  have eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  rw [eq] at opt
  exact aug_optimal_of_combined opt

end ConvexOrthogonal.Flow.Network
