import ConvexOrthogonal.SeriesParallel.ChainCost
import ConvexOrthogonal.SeriesParallel.Shortening
import ConvexOrthogonal.SeriesParallel.States

/-! §4.2, `le:23`. Simultaneous preservation of both chain summaries. -/
namespace ConvexOrthogonal.Chain
open Letter

private theorem next_flip {x y : Letter} {w : Word}
    (ht : NoPair T (x :: y :: w)) (hf : NoPair F (x :: y :: w)) : y = x.flip := by
  have t := ((noPair_cons _ _ _).mp ht).2
  have f := ((noPair_cons _ _ _).mp hf).2
  cases x <;> cases y <;> simp_all [Letter.flip]

/-- For type II, delete the first two turns whenever the word contains
at least three. The new first turn equals the old one. -/
theorem shorten_ii (w : Word) (ht : NoPair T w) (hf : NoPair F w) :
    ∃ v : Word, NoPair T v ∧ NoPair F v ∧ summary v = summary w ∧
      v.length ≤ w.length ∧ v.length ≤ 2 := by
  match w with
  | [] | [_] | [_, _] => exact ⟨_, ht, hf, rfl, Nat.le_refl _, by simp⟩
  | x :: y :: z :: zs =>
    have hy := next_flip ht hf
    have ht' := ((noPair_cons _ _ _).mp ht).1
    have hf' := ((noPair_cons _ _ _).mp hf).1
    have hz := next_flip ht' hf'
    obtain ⟨v, vt, vf, hsum, hle, bound⟩ := shorten_ii (z :: zs)
      ((noPair_cons _ _ _).mp ht').1 ((noPair_cons _ _ _).mp hf').1
    refine ⟨v, vt, vf, hsum.trans ?_, ?_, bound⟩
    · rw [hz, hy, flip_flip]
      cases x <;> simp [summary, Letter.flip, Letter.val] <;> omega
    · simp only [List.length_cons] at hle ⊢
      omega

/-- The parameter k is four in §4 and three in §5. -/
def Bounded (k : Nat) (t : PathType) (w : Word) : Prop :=
  Admissible t w ∧ (t = .O → caps w ≤ k)

instance (k : Nat) (t : PathType) (w : Word) : Decidable (Bounded k t w) := by
  unfold Bounded Admissible NoPair
  infer_instance

theorem bounded_four (t : PathType) (w : Word) :
    Bounded 4 t w ↔ Admissible t w := ⟨And.left, fun h => ⟨h, h.2⟩⟩

private theorem bounded_inner {k : Nat} {w : Word} (h : NoPair F w) :
    Bounded k .I w := ⟨⟨h, by simp⟩, by simp⟩

private theorem bounded_mixed (k : Nat) (w : Word) (h : Bounded k .O w) :
    ∃ v, Bounded k .O v ∧ Bounded k .I (bar v) ∧ summary v = summary w ∧
      v.length ≤ w.length ∧ v.length ≤ k + 3 := by
  obtain ⟨v, hn, hs, hc, hl, hb⟩ := shorten_outer w h.1.1
  have hw := h.2 rfl
  refine ⟨v, ⟨⟨hn, ?_⟩, ?_⟩, bounded_inner ((noPair_bar _ _).mpr hn), hs, hl, by omega⟩
  · rw [hc]
    exact h.1.2
  · rw [hc]
    exact h.2

/-- In the IO case perform the shortening on R, then reverse back to L.
No joint realization assumption beyond the concrete pair is needed. -/
theorem shorten_chain (k : Nat) (t : PairType) (w : Word)
    (hl : Bounded k t.left w) (hr : Bounded k t.right (bar w)) :
    ∃ v, Bounded k t.left v ∧ Bounded k t.right (bar v) ∧
      summary v = summary w ∧ summary (bar v) = summary (bar w) ∧
      v.length ≤ w.length ∧ v.length ≤ k + 3 := by
  cases t with
  | II =>
    obtain ⟨v, ht, hf, hs, le, bound⟩ := shorten_ii w
      ((noPair_bar F w).mp hr.1.1) hl.1.1
    exact ⟨v, bounded_inner hf, bounded_inner ((noPair_bar F v).mpr ht),
      hs, summary_bar hs, le, by omega⟩
  | OI =>
    obtain ⟨v, hv, hb, hs, le, bound⟩ := bounded_mixed k w hl
    exact ⟨v, hv, hb, hs, summary_bar hs, le, bound⟩
  | IO =>
    obtain ⟨v, hv, hb, hs, le, bound⟩ := bounded_mixed k (bar w) hr
    refine ⟨bar v, hb, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bar_bar]
      exact hv
    · simpa only [bar_bar] using summary_bar hs
    · simpa only [bar_bar] using hs
    · simpa only [bar_length] using le
    · simpa only [bar_length] using bound

variable {D : Type} {u v : PoleSpec D}

/-- A chain has a single inside dart at a pole. Its only sector in the
expansion has size four. The order outside the expansion is unrestricted. -/
theorem port_match (r : PortRecord u) (h : u.inside.length = 1) :
    r.Matches u.inside [] 4 := by
  refine ⟨?_, ?_, r.alpha_of_single h⟩
  · have hp := r.block_perm
    cases e : u.inside with
    | nil => simp [e] at h
    | cons x xs =>
      have he : xs = [] := by simpa [e] using h
      rw [e, he] at hp
      rw [he]
      exact hp.eq_singleton
  · simp [PortRecord.insideSectors, r.block_perm.length_eq, h]

/-- Check an exact state on an actual assignment to a chain. -/
def Realizes (k n : Nat) (s : State u v) (a : Assignment) : Prop :=
  a.vertices = n ∧ a.Valid ∧
  s.portU.Matches u.inside [] 4 ∧ s.portV.Matches v.inside [] 4 ∧
  Bounded k s.kind.left a.left ∧ Bounded k s.kind.right a.right ∧
  summary a.left = s.L ∧ summary a.right = s.R

/-- Test used at table construction. No existential search over placements. -/
def Accepts (k : Nat) (s : State u v) (w : Word) : Prop :=
  Bounded k s.kind.left w ∧ Bounded k s.kind.right (bar w) ∧
  summary w = s.L ∧ summary (bar w) = s.R

instance (k : Nat) (s : State u v) (w : Word) : Decidable (Accepts k s w) := by
  unfold Accepts
  infer_instance

variable {s : State u v} {k n : Nat} {w : Word} {a : Assignment}

theorem Realizes.accepts (h : Realizes k n s a) : Accepts k s a.left := by
  obtain ⟨_, ha, _, _, hl, hr, h₁, h₂⟩ := h
  rw [Assignment.right_eq ha] at hr h₂
  exact ⟨hl, hr, h₁, h₂⟩

theorem Accepts.realize (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (h : Accepts k s w) (n : Nat) :
    ∃ a, Realizes k n s a ∧ a.left = w ∧ a.cost = w.length - n := by
  obtain ⟨a, hn, ha, hl, hr, hc, _⟩ := (le_23_cost n w).1
  refine ⟨a, ⟨hn, ha, port_match _ hu, port_match _ hv, ?_⟩, hl, hc⟩
  rw [hl, hr]
  exact h

theorem Realizes.shorten (h : Realizes k n s a) :
    ∃ w, Accepts k s w ∧ w.length ≤ k + 3 ∧ w.length - n ≤ a.cost := by
  obtain ⟨hl, hr, hL, hR⟩ := h.accepts
  obtain ⟨w, hw, hb, hs, ht, le, bound⟩ := shorten_chain k s.kind a.left hl hr
  have hnum := h.1
  have hc := a.lower_bound
  exact ⟨w, ⟨hw, hb, hs.trans hL, ht.trans hR⟩, bound, by omega⟩

end ConvexOrthogonal.Chain
