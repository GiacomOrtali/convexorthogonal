module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# §§5.4–5.6. Counting choices and summing the R-node bounds

The lemmas count actual subsets of eligible children and give explicit
inequalities for the sums in `le:R-bases`, `le:all-R-outputs` and
`th:general-variable-embedding`. The time estimates here are arithmetic
estimates on those expressions. Verifying the running time of each
subroutine or the graph-to-SPQR reduction is a separate task.
-/
@[expose] public section
namespace ConvexOrthogonal.MessageBounds
open Finset

section Choices
variable {E : Type*} [DecidableEq E]

/-- At most three additional non-chain children are selected. -/
def choices (s : Finset E) := s.powerset.filter (fun t => t.card ≤ 3)

theorem choices_eq (s : Finset E) :
    choices s = (range 4).biUnion (fun j => s.powersetCard j) := by
  ext t
  simp only [choices, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
  exact ⟨fun ⟨h, le⟩ => ⟨t.card, by omega, h, rfl⟩,
    fun ⟨j, lt, h, eq⟩ => ⟨h, by omega⟩⟩

/-- Count by cardinality. The empty set occurs even for an empty set of
eligible children. -/
theorem choices_card (s : Finset E) :
    (choices s).card = ∑ j ∈ range 4, s.card.choose j := by
  rw [choices_eq, card_biUnion]
  · simp only [card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

/-- The reference edge e is excluded from eligibility. -/
theorem at_reference (face eligible : Finset E) {e : E} (he : e ∈ face)
    (h : eligible ⊆ face.erase e) :
    (choices eligible).card ≤ 4 * face.card ^ 3 := by
  have hp : face.card > 0 := card_pos.mpr ⟨e, he⟩
  have hb := card_le_card h
  rw [card_erase_of_mem he] at hb
  rw [choices_card]
  calc
    _ ≤ ∑ _j ∈ range 4, face.card ^ 3 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) j).trans
        (Nat.pow_le_pow_right hp (by omega)))
    _ = _ := by simp

/-- Number of pairs (reference edge, additional frozen set) on one face.
The constant factors for port states, queries and mirror embeddings are
independent of this count. -/
def mixed (face : Finset E) (eligible : E → Finset E) :=
  ∑ e ∈ face, (choices (eligible e)).card

theorem mixed_bound (face : Finset E) (eligible : E → Finset E)
    (h : ∀ e ∈ face, eligible e ⊆ face.erase e) :
    mixed face eligible ≤ 4 * face.card ^ 4 := by
  calc
    _ ≤ ∑ _e ∈ face, 4 * face.card ^ 3 :=
      sum_le_sum (fun e he => at_reference face (eligible e) he (h e he))
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]; ring

end Choices

variable {F : Type*}

/-- Sum of powers is at most the power of the sum for positive exponents. -/
theorem powers_le (s : Finset F) (l : F → Nat) (k : Nat) :
    (∑ i ∈ s, l i ^ (k+1)) ≤ (∑ i ∈ s, l i) ^ (k+1) := by
  rw [pow_succ, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) hi) _)

variable (m : Nat) (faces : Finset F) (l d : F → Nat)

/-- `le:R-bases`. Here d f counts the ordered pairs in which f is the
second face. The three terms cover initialization, reversal and masking. -/
theorem bases (lengths : (∑ f ∈ faces, l f) = 2*m)
    (pos : ∀ f ∈ faces, 0 < l f) (adj : ∀ f ∈ faces, d f ≤ l f) :
    m^2 + (∑ f ∈ faces, m*(l f+1)) + (∑ f ∈ faces, d f*(m*(1+l f))) ≤
      7*m^2 + m*(∑ f ∈ faces, l f^2) := by
  have hr : (∑ f ∈ faces, m*(l f+1)) ≤ 4*m^2 := by
    calc
      _ ≤ ∑ f ∈ faces, (2*m)*l f := by
        apply sum_le_sum
        intro f hf
        calc
          _ ≤ m*(2*l f) := Nat.mul_le_mul_left _ (by have := pos f hf; omega)
          _ = _ := by ring
      _ = _ := by rw [← mul_sum, lengths]; ring
  have hm : (∑ f ∈ faces, d f*(m*(1+l f))) ≤ 2*m^2 + m*(∑ f ∈ faces, l f^2) := by
    calc
      _ ≤ ∑ f ∈ faces, (m*l f + m*l f^2) := by
        apply sum_le_sum
        intro f hf
        calc
          _ ≤ l f*(m*(1+l f)) := Nat.mul_le_mul_right _ (adj f hf)
          _ = _ := by ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, lengths, ← mul_sum]; ring
  omega

/-- Number of bases, including the all-I configuration. -/
theorem base_count (lengths : (∑ f ∈ faces, l f) = 2*m)
    (pos : ∀ f ∈ faces, 0 < l f) (adj : ∀ f ∈ faces, d f ≤ l f) :
    1 + faces.card + (∑ f ∈ faces, d f) ≤ 1 + 4*m := by
  have h₁ : (∑ _f ∈ faces, 1 : Nat) ≤ ∑ f ∈ faces, l f := sum_le_sum pos
  have h₂ := sum_le_sum adj
  simp at h₁
  omega

/-- `le:all-R-outputs`. The terms are the base work bound, one unit of
linear work per reference edge for type II and the mixed cases. -/
theorem all_outputs {E : Type*} [DecidableEq E] (edge : F → Finset E)
    (eligible : F → E → Finset E)
    (h : ∀ f ∈ faces, ∀ e ∈ edge f, eligible f e ⊆ (edge f).erase e) :
    (7*m^2 + m*(∑ f ∈ faces, (edge f).card^2)) + m^2 +
      (∑ f ∈ faces, m * mixed (edge f) (eligible f)) ≤
      8*(m^2 + m*(∑ f ∈ faces, (edge f).card^4)) := by
  have h₁ : (∑ f ∈ faces, (edge f).card^2) ≤ ∑ f ∈ faces, (edge f).card^4 := by
    apply sum_le_sum
    intro f _
    by_cases hz : (edge f).card = 0
    · simp [hz]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : (∑ f ∈ faces, m * mixed (edge f) (eligible f)) ≤
      4*(m*(∑ f ∈ faces, (edge f).card^4)) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro f hf
    rw [mul_left_comm 4 m]
    exact Nat.mul_le_mul_left m (mixed_bound _ _ (h f hf))
  have := Nat.mul_le_mul_left m h₁
  omega

/-- Per-node expression in the proof of Theorem 1.3. -/
theorem one_node (lengths : (∑ f ∈ faces, l f) = 2*m) :
    m^2 + m*(∑ f ∈ faces, l f^4) ≤ 17*m^5 := by
  have h : m^2 ≤ m^5 := by
    by_cases hz : m = 0
    · simp [hz]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have hp := powers_le faces l 3
  rw [lengths] at hp
  calc
    _ ≤ m^5 + m*(2*m)^4 := Nat.add_le_add h (Nat.mul_le_mul_left _ hp)
    _ = _ := by ring

/-- Bounded face-length remark following Theorem 1.3. -/
theorem bounded_faces (lengths : (∑ f ∈ faces, l f) = 2*m) (L : Nat)
    (bound : ∀ f ∈ faces, l f ≤ L) :
    (∑ f ∈ faces, l f^4) ≤ 2*m*L^3 := by
  rw [← lengths, sum_mul]
  apply sum_le_sum
  intro f hf
  rw [show l f ^ 4 = l f * l f ^ 3 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound f hf) _)

section Global
variable {N : Type*} (nodes : Finset N) (size : N → Nat)
    (fs : N → Finset F) (len : N → F → Nat)

/-- `th:general-variable-embedding`. Aggregate over arbitrary R-nodes,
including the empty set. The skeleton bound is left as a variable. -/
theorem total_time (lengths : ∀ i ∈ nodes, (∑ f ∈ fs i, len i f) = 2*size i)
    {B : Nat} (skeleton : (∑ i ∈ nodes, size i) ≤ B) :
    (∑ i ∈ nodes, ((size i)^2 + size i*(∑ f ∈ fs i, len i f^4))) ≤ 17*B^5 := by
  calc
    _ ≤ ∑ i ∈ nodes, 17*(size i)^5 :=
      sum_le_sum (fun i hi => one_node _ _ _ (lengths i hi))
    _ ≤ 17*B^5 := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((powers_le nodes size 4).trans (Nat.pow_le_pow_left skeleton 5))

theorem total_space {B : Nat} (skeleton : (∑ i ∈ nodes, size i) ≤ B) :
    (∑ i ∈ nodes, size i^2) ≤ B^2 :=
  (powers_le nodes size 1).trans (Nat.pow_le_pow_left skeleton 2)

theorem total_bounded_faces (lengths : ∀ i ∈ nodes, (∑ f ∈ fs i, len i f) = 2*size i)
    (L : Nat) (bound : ∀ i ∈ nodes, ∀ f ∈ fs i, len i f ≤ L) :
    (∑ i ∈ nodes, ((size i)^2 + size i*(∑ f ∈ fs i, len i f^4))) ≤
      (1+2*L^3)*(∑ i ∈ nodes, size i^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ (size i)^2 + size i*(2*size i*L^3) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (bounded_faces _ _ _ (lengths i hi) L (bound i hi))) _
    _ = _ := by ring

end Global
end ConvexOrthogonal.MessageBounds
