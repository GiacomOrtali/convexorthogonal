import ConvexOrthogonal.PlaneGraphs.Rounding
import ConvexOrthogonal.GeneralBiconnected.Leaf

/-!
# Rounding via a circulation (§3.4)

For rounding only, add one node. An auxiliary arc joins the node
to each old vertex, oriented towards the old vertex for a supply
and away from it for a demand. Zero amounts do no work.
-/

namespace ConvexOrthogonal.Flow.Network
variable {V A : Type} (N : Network V A) (b : V → ℤ)

def auxiliary : Network (V ⊕ Unit) V where
  src v := if 0 ≤ b v then .inr () else .inl v
  dst v := if 0 ≤ b v then .inl v else .inr ()
  cost _ := 0

def load (v : V) := |b v|

def close := N.leaf.combine (auxiliary b)

variable [Fintype V] [Fintype A]

theorem close_value (f : A → ℝ) (g : V → ℝ) :
    (N.close b).value (Sum.elim f g) = N.value f := by
  rw [close, value_combine]
  simp [auxiliary, leaf, value]

variable [DecidableEq V]

private theorem aux_div (x : V) : (auxiliary b).div (load b) (.inl x) = -b x := by
  rw [div,Finset.sum_eq_single x]
  · by_cases h : 0 ≤ b x
    · simp [auxiliary,h,load,abs_of_nonneg h]
    · simp [auxiliary,h,load,abs_of_neg (lt_of_not_ge h)]
  · intro y _ hne
    by_cases h : 0 ≤ b y <;> simp [auxiliary,h,hne]
  · simp

theorem close_div (f : A → ℤ) (x : V) :
    (N.close b).div (Sum.elim f (load b)) (.inl x) = N.div f x - b x := by
  rw [close, div_combine,leaf_div,aux_div,sub_eq_add_neg]

variable {N b} {u : A → ℤ} {r : A → ℝ}

theorem RealFeasible.circulation (h : N.RealFeasible u b r) (y : V ⊕ Unit) :
    (N.close b).div (Sum.elim r (lift (load b))) y = 0 := by
  have old (x : V) : (N.close b).div (Sum.elim r (lift (load b))) (.inl x) = 0 := by
    rw [close,div_combine,leaf_div,h.2,div_lift,aux_div,Int.cast_neg,add_neg_cancel]
  rcases y with x | ⟨⟩
  · exact old x
  · have total := (N.close b).sum_div (Sum.elim r (lift (load b)))
    rw [Fintype.sum_sum_type] at total
    simpa [old] using total

theorem restrict_rounding (h : N.RealFeasible u b r) {g : A ⊕ V → ℤ}
    (zero : ∀ x, (N.close b).div g x = 0) (round : Rounded (Sum.elim r (lift (load b))) g)
    (cmp : (N.close b).value (lift g) ≤ (N.close b).value (Sum.elim r (lift (load b)))) :
    N.Feasible u b (g ∘ Sum.inl) ∧ Rounded r (g ∘ Sum.inl) ∧
      N.value (lift (g ∘ Sum.inl)) ≤ N.value r := by
  have fixed (v) : g (.inr v) = load b v := round.fixed rfl
  have eq : g = Sum.elim (g ∘ Sum.inl) (load b) := by
    funext a
    rcases a with a | v
    · rfl
    · exact fixed v
  have rd : Rounded r (g ∘ Sum.inl) := fun a => round (.inl a)
  refine ⟨⟨rd.bounded h.1,fun x => ?_⟩,rd,?_⟩
  · specialize zero (.inl x)
    rw [eq, close_div] at zero
    exact sub_eq_zero.mp zero
  · have lifted : lift g = Sum.elim (lift (g ∘ Sum.inl)) (lift (load b)) := by
      funext a
      rcases a with a | v
      · rfl
      · exact congrArg Int.cast (fixed v)
    rw [lifted, close_value, close_value] at cmp
    exact cmp

/-- Every real optimum can be rounded, preserving all integral arcs
and the exact objective. The proof rounds only a circulation. -/
theorem round_optimum (h : N.RealFeasible u b r)
    (best : ∀ s, N.RealFeasible u b s → N.value r ≤ N.value s) :
    ∃ f, N.Optimal u b f ∧ Rounded r f ∧ N.value (lift f) = N.value r := by
  obtain ⟨g,hg,rg,cmp⟩ := round_flow (N := N.close b) (b := fun _ => 0)
    (Sum.elim r (lift (load b))) (fun x => by rw [h.circulation]; simp)
  obtain ⟨hf,rd,le⟩ := restrict_rounding h hg rg cmp
  exact ⟨_,⟨hf,fun s hs => le.trans (best s hs)⟩,rd,le_antisymm le (best _ hf.real)⟩

end ConvexOrthogonal.Flow.Network
