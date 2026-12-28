module

public import ConvexOrthogonal.GeneralBiconnected.LocalRepair

/-!
# Truncated distance update (`le:local-flow-repair`, Step 3)

Costs may be real. A shortest-path output is specified only by witnesses
and lower bounds on walk lengths. No feasibility condition on the updated
potential is imposed on the shortest-path solver.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} (N : Network V A)

/-- False denotes the forward direction, true the reverse. -/
abbrev Move (A : Type*) := A × Bool

def tail (m : Move A) : V := if m.2 then N.dst m.1 else N.src m.1
def head (m : Move A) : V := if m.2 then N.src m.1 else N.dst m.1
def room (u f : A → ℤ) (m : Move A) : ℤ := if m.2 then f m.1 else u m.1 - f m.1
noncomputable def length (π : V → ℝ) (m : Move A) : ℝ :=
  if m.2 then -N.reduced π m.1 else N.reduced π m.1

inductive Walk (u f : A → ℤ) : V → V → List (Move A) → Prop
  | nil (s : V) : Walk u f s s []
  | cons {t : V} {m : Move A} {p : List (Move A)} :
      0 < room u f m → Walk u f (N.head m) t p →
      Walk u f (N.tail m) t (m :: p)

noncomputable def distance (π : V → ℝ) (p : List (Move A)) := (p.map (N.length π)).sum

abbrev Reaches (u f : A → ℤ) (s t : V) := Relation.ReflTransGen (N.Residual u f) s t

/-- Only values at reachable vertices matter. The lower bound is over
all residual walks, including the empty walk at the source. -/
def Distances (u f : A → ℤ) (π : V → ℝ) (s : V) (δ : V → ℝ) : Prop :=
  ∀ t, N.Reaches u f s t →
    (∃ p, N.Walk u f s t p ∧ N.distance π p = δ t) ∧
    ∀ p, N.Walk u f s t p → δ t ≤ N.distance π p

noncomputable def shift (u f : A → ℤ) (s t : V) (δ : V → ℝ) (x : V) : ℝ := by
  classical
  exact if N.Reaches u f s x then min (δ x) (δ t) else δ t

variable {N} {u f : A → ℤ} {π δ : V → ℝ} {s t : V} {m : Move A} {p : List (Move A)}

theorem residual_of_room (N : Network V A) (h : 0 < room u f m) :
    N.Residual u f (N.tail m) (N.head m) := by
  obtain ⟨e, d⟩ := m
  cases d
  · exact ⟨e, .inl ⟨rfl, rfl, sub_pos.mp h⟩⟩
  · exact ⟨e, .inr ⟨rfl, rfl, h⟩⟩

theorem length_nonneg (hp : N.Potential u f π) (h : 0 < room u f m) :
    0 ≤ N.length π m := by
  obtain ⟨e, d⟩ := m
  cases d
  · exact (hp e).1 (sub_pos.mp h)
  · exact neg_nonneg.mpr ((hp e).2 h)

theorem length_shift (N : Network V A) (π ε : V → ℝ) (m : Move A) :
    N.length (fun x => π x + ε x) m =
      N.length π m + ε (N.tail m) - ε (N.head m) := by
  obtain ⟨e, d⟩ := m
  cases d <;> simp [length, reduced, tail, head] <;> ring

theorem Walk.snoc (h : N.Walk u f s (N.tail m) p) (hr : 0 < room u f m) :
    N.Walk u f s (N.head m) (p ++ [m]) := by
  generalize he : N.tail m = x at h
  induction h with
  | nil x => rw [← he]; exact .cons hr (.nil _)
  | cons hm _ ih => exact .cons hm (ih he)

theorem Walk.nonneg (h : N.Walk u f s t p) (hp : N.Potential u f π) :
    0 ≤ N.distance π p := by
  induction h with
  | nil => exact le_rfl
  | cons hr _ ih =>
    rw [distance, List.map_cons, List.sum_cons]
    exact add_nonneg (length_nonneg hp hr) ih

theorem Walk.shift (h : N.Walk u f s t p) (π ε : V → ℝ) :
    N.distance (fun x => π x + ε x) p = N.distance π p + ε s - ε t := by
  induction h with
  | nil => simp [distance]
  | cons hr _ ih =>
    simp only [distance, List.map_cons, List.sum_cons, length_shift] at ih ⊢
    rw [ih]
    ring

theorem Walk.zero (h : N.Walk u f s t p) (hp : N.Potential u f π)
    (hz : N.distance π p = 0) : ∀ a ∈ p, N.length π a = 0 := by
  induction h with
  | nil => simp
  | @cons t m p hr ht ih =>
    change N.length π m + N.distance π p = 0 at hz
    have h1 := length_nonneg hp hr
    have h2 := ht.nonneg hp
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · linarith
    · exact ih (by linarith) a ha

theorem Distances.triangle (h : N.Distances u f π s δ) (hr : 0 < room u f m)
    (hx : N.Reaches u f s (N.tail m)) :
    δ (N.head m) ≤ δ (N.tail m) + N.length π m := by
  obtain ⟨p, walk, eq⟩ := (h _ hx).1
  have hy := hx.tail (N.residual_of_room hr)
  have := (h _ hy).2 _ (walk.snoc hr)
  rw [← eq]
  simpa [distance] using this

theorem Distances.truncated (h : N.Distances u f π s δ) (hp : N.Potential u f π)
    (t : V) (hr : 0 < room u f m) :
    0 ≤ N.length (fun x => π x + N.shift u f s t δ x) m := by
  classical
  have hn := length_nonneg hp hr
  rw [length_shift, sub_nonneg]
  unfold shift
  by_cases hx : N.Reaches u f s (N.tail m)
  · have hy := hx.tail (N.residual_of_room hr)
    rw [ite_eq_left hx, ite_eq_left hy]
    have tri := h.triangle hr hx
    rcases le_total (δ (N.tail m)) (δ t) with ha | ha
    · rw [min_eq_left ha]
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right ha]
      exact le_trans (min_le_right _ _) (by linarith)
  · rw [ite_eq_right hx]
    split
    · exact le_trans (min_le_right _ _) (by linarith)
    · linarith

theorem Distances.update (h : N.Distances u f π s δ) (hp : N.Potential u f π) (t : V) :
    N.Potential u f (fun x => π x + N.shift u f s t δ x) := by
  intro e
  constructor
  · intro he
    exact h.truncated (m := (e,false)) hp t (sub_pos.mpr he)
  · intro he
    exact neg_nonneg.mp (h.truncated (m := (e,true)) hp t he)

theorem Distances.tight (h : N.Distances u f π s δ) (hp : N.Potential u f π)
    (ht : N.Reaches u f s t) (walk : N.Walk u f s t p) (short : N.distance π p = δ t) :
    ∀ m ∈ p, N.length (fun x => π x + N.shift u f s t δ x) m = 0 := by
  classical
  have hs : N.Reaches u f s s := .refl
  obtain ⟨_, w, e⟩ := (h _ hs).1
  have h0 : δ s = 0 := le_antisymm ((h _ hs).2 _ (.nil s)) (e ▸ w.nonneg hp)
  have hn : 0 ≤ δ t := short ▸ walk.nonneg hp
  apply walk.zero (h.update hp t)
  rw [walk.shift, short]
  simp [shift, hs, ht, h0, min_eq_left hn]

end ConvexOrthogonal.Flow.Network
