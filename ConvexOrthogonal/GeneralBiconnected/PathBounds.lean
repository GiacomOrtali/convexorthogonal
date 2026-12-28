module

public import ConvexOrthogonal.GeneralBiconnected.PotentialBounds
public import ConvexOrthogonal.PlaneGraphs.Routing
import Mathlib.Data.Fintype.Card

/-!
# Potential range and shortest-path lengths (§5.4)

The connected network H below can be just the artificial arcs. We
count its arcs, not all the edges of a complete graph on its vertices.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A E : Type*} {N : Network V A} {H : Network V E}
variable {π : V → ℝ} {M : ℝ} {u f : A → ℤ} {s t : V} {p : List (Move A)}

private theorem chain_bound (h : N.Walk (fun _ => 1) (fun _ => 0) s t p)
    (gap : ∀ a, π (N.dst a) - π (N.src a) ≤ M) :
    π t - π s ≤ (p.length : ℝ) * M := by
  induction h with
  | nil => simp
  | @cons t m p hr _ ih =>
    have hstep : π (N.head m) - π (N.tail m) ≤ M := by
      obtain ⟨e, d⟩ := m
      cases d
      · exact gap e
      · exact (lt_irrefl (0 : ℤ) hr).elim
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Sum a one-sided endpoint bound along a simple connecting path. -/
theorem Connected.range [Fintype E] (conn : H.Connected)
    (hM : 0 ≤ M) (gap : ∀ a, π (H.dst a) - π (H.src a) ≤ M) (s t : V) :
    |π t - π s| ≤ (Fintype.card E : ℝ) * M := by
  have oneWay (x y : V) : π y - π x ≤ (Fintype.card E : ℝ) * M := by
    let K : Network V E := { H with cost := fun _ => 0 }
    have hk : K.Connected := conn
    have hp : K.Potential (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
      simp [Potential, reduced, K]
    have reach := hk.residual (u := fun _ => 1) (f := fun _ => 0) (fun _ => by decide) x y
    obtain ⟨q, w, simple, _⟩ := exists_shortest hp reach
    have hlen : q.length ≤ Fintype.card E := by simpa using simple.length_le_card
    exact le_trans (chain_bound w gap) (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hM)
  exact abs_le.mpr ⟨by linarith [oneWay t s], oneWay s t⟩

/-- Each original or reverse residual length is bounded by the maximum
absolute cost plus the potential range. -/
theorem length_le {C R : ℝ} (hc : ∀ a, |N.cost a| ≤ C)
    (range : ∀ x y, |π y - π x| ≤ R) (m : Move A) : N.length π m ≤ C + R := by
  have h1 := abs_le.mp (hc m.1)
  have h2 := abs_le.mp (range (N.dst m.1) (N.src m.1))
  unfold length reduced
  split <;> linarith

theorem simple_distance_le [Fintype A] {C R : ℝ} (h : 0 ≤ C + R)
    (hc : ∀ a, |N.cost a| ≤ C) (range : ∀ x y, |π y - π x| ≤ R)
    (simple : (p.map Prod.fst).Nodup) :
    N.distance π p ≤ (Fintype.card A : ℝ) * (C + R) := by
  have hlen : p.length ≤ Fintype.card A := by simpa using simple.length_le_card
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (p.length : ℝ) ≤ (Fintype.card A : ℝ) by exact_mod_cast hlen) h)
  clear simple hlen
  induction p with
  | nil => simp [distance]
  | cons m p ih =>
    change N.length π m + N.distance π p ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add ih (length_le hc range m)

/-- Explicit cubic-size bound in terms of the two arc counts and the
cost scale when both arc counts and M are linear. -/
theorem shortest_distance_bound [Fintype E] [Fintype A]
    (conn : H.Connected) (hM : 0 ≤ M)
    (gap : ∀ e, π (H.dst e) - π (H.src e) ≤ M) (hc : ∀ a, |N.cost a| ≤ M)
    (hp : N.Potential u f π) {δ} (hd : N.Distances u f π s δ) (ht : N.Reaches u f s t) :
    0 ≤ δ t ∧ δ t ≤ (Fintype.card A : ℝ) * (M + (Fintype.card E : ℝ) * M) := by
  obtain ⟨_, walk, eq⟩ := (hd _ ht).1
  obtain ⟨q, wq, simple, _⟩ := exists_shortest hp ht
  refine ⟨eq ▸ walk.nonneg hp, le_trans ((hd _ ht).2 q wq) ?_⟩
  exact simple_distance_le (add_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hM))
    hc (conn.range hM gap) simple

end ConvexOrthogonal.Flow.Network
