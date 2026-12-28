module

public import ConvexOrthogonal.GeneralBiconnected.Distances

/-!
# Augmentation along a shortest residual path (`le:local-flow-repair`)

We only need the property that the path uses no original arc twice.
The actual changes are computed in reverse path order.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} {N : Network V A} {u f : A → ℤ}
variable {π : V → ℝ} {s t : V} {m : Move A} {p : List (Move A)} {k : ℤ}

def bottleneck (u f : A → ℤ) (p : List (Move A)) (cap : ℤ) :=
  p.foldr (fun m a => min (room u f m) a) cap

theorem Walk.bottleneck_spec (w : N.Walk u f s t p) (cap : ℤ) (hc : 0 < cap) :
    0 < bottleneck u f p cap ∧ bottleneck u f p cap ≤ cap ∧
    ∀ a ∈ p, bottleneck u f p cap ≤ room u f a := by
  induction w with
  | nil => exact ⟨hc, le_rfl, by simp⟩
  | @cons t m p hr _ ih =>
    change 0 < min _ (bottleneck _ _ _ _) ∧ _ ∧ _
    rw [show bottleneck u f (m :: p) cap = min (room u f m) (bottleneck u f p cap) from rfl]
    refine ⟨lt_min hr ih.1, le_trans (min_le_right _ _) ih.2.1, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih.2.2 _ ha)

variable [DecidableEq A]

def pushOne (f : A → ℤ) (m : Move A) (k : ℤ) (e : A) :=
  if m.1 = e then (if m.2 then f e - k else f e + k) else f e

def push (f : A → ℤ) (k : ℤ) : List (Move A) → A → ℤ
  | [] => f
  | a :: q => pushOne (push f k q) a k

theorem push_unused {e : A} (h : e ∉ p.map Prod.fst) : push f k p e = f e := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    simp [push, pushOne, Ne.symm h.1, ih h.2]

theorem pushOne_spec (hf : Bounds u f) (hp : N.Potential u f π)
    (hk : 0 < k) (hle : k ≤ room u f m) (ht : N.length π m = 0) :
    Bounds u (pushOne f m k) ∧ N.Potential u (pushOne f m k) π := by
  constructor
  · intro e
    by_cases h : m.1 = e
    · subst e
      have := hf m.1
      unfold room at hle
      simp only [pushOne, ↓reduceIte]
      split <;> split at hle <;> first | contradiction | omega
    · simpa [pushOne, h] using hf e
  · intro e
    by_cases h : m.1 = e
    · subst e
      have hr : N.reduced π m.1 = 0 := by
        unfold length at ht
        split at ht <;> simpa using ht
      simp [hr]
    · simpa [pushOne, h] using hp e

theorem push_spec (hf : Bounds u f) (hp : N.Potential u f π)
    (hk : 0 < k) (hle : ∀ a ∈ p, k ≤ room u f a)
    (ht : ∀ a ∈ p, N.length π a = 0) (simple : (p.map Prod.fst).Nodup) :
    Bounds u (push f k p) ∧ N.Potential u (push f k p) π := by
  induction p with
  | nil => exact ⟨hf, hp⟩
  | cons a q ih =>
    rw [List.map_cons, List.nodup_cons] at simple
    have hq := ih (fun m hm => hle m (by simp [hm])) (fun m hm => ht m (by simp [hm])) simple.2
    have hroom : k ≤ room u (push f k q) a := by
      unfold room
      rw [push_unused simple.1]
      exact hle a (by simp)
    exact pushOne_spec hq.1 hq.2 hk hroom (ht a (by simp))

variable [Fintype A] [DecidableEq V]

theorem div_pushOne (N : Network V A) (f : A → ℤ) (m : Move A) (k : ℤ) (x : V) :
    N.div (pushOne f m k) x - N.div f x =
      (if N.tail m = x then k else 0) - (if N.head m = x then k else 0) := by
  unfold div
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m.1]
  · obtain ⟨e, d⟩ := m
    cases d <;> by_cases hs : N.src e = x <;> by_cases ht : N.dst e = x <;>
      simp [pushOne, tail, head, hs, ht]
  · intro e _ he
    simp [pushOne, Ne.symm he]
  · simp

theorem Walk.div_push (w : N.Walk u f s t p) (k : ℤ) (x : V) :
    N.div (push f k p) x - N.div f x =
      (if s = x then k else 0) - (if t = x then k else 0) := by
  induction w with
  | nil => simp [push]
  | @cons t m p _ _ ih =>
    have := N.div_pushOne (push f k p) m k x
    rw [push]
    omega

variable [Fintype V] {b : V → ℤ}

/-- Every positive integral augmentation reduces total positive
imbalance by exactly the amount sent. -/
theorem Walk.excess_push (w : N.Walk u f s t p) (hk : 0 < k)
    (hs : k ≤ N.deficit b f s) (ht : k ≤ -N.deficit b f t) :
    excess (N.deficit b (push f k p)) = excess (N.deficit b f) - k := by
  have hst : s ≠ t := by intro h; subst t; omega
  have step (x : V) :
      max (N.deficit b (push f k p) x) 0 =
        max (N.deficit b f x) 0 - (if s = x then k else 0) := by
    have hx := w.div_push k x
    unfold deficit at hs ht ⊢
    by_cases h : s = x
    · subst x
      simp only [Ne.symm hst, ↓reduceIte] at hx ⊢
      omega
    by_cases h' : t = x
    · subst x
      simp only [hst, ↓reduceIte] at hx ⊢
      omega
    simp only [h, h', ↓reduceIte] at hx ⊢
    omega
  unfold excess
  simp_rw [step]
  simp [Finset.sum_sub_distrib]

end ConvexOrthogonal.Flow.Network
