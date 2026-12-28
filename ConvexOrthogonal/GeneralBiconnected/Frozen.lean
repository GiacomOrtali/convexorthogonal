import ConvexOrthogonal.SeriesParallel.ChainTable
import ConvexOrthogonal.GeneralBiconnected.Tables

/-!
# §5.3.2, Representing the Children (`sec:oracle-represent`)

A frozen child is replaced by one word per side independently. To obtain
the nine-slot bound on an internal side, reverse that side and use the same
shortening algorithm as on an outer side. The cap count on the reversed
side is bounded using its rotation alone.
-/
namespace ConvexOrthogonal.Frozen
open Letter
variable {D : Type} {u v : PoleSpec D}

theorem shorten_inner (w : Word) (hn : NoPair F w) (hr : rot w ≤ 5) :
    ∃ z, Admissible .I z ∧ summary z = summary w ∧ z.length ≤ 9 := by
  have hp := (noPair_bar T w).mpr hn
  have hc : caps (bar w) ≤ 6 := by
    by_cases h : bar w = []
    · simp [h, caps, pairs]
    have eq := caps_eq (bar w) h hp
    rw [rot_bar] at eq
    split at eq <;> split at eq <;> omega
  obtain ⟨z, hz, hs, _, _, hl⟩ := shorten_outer _ hp
  refine ⟨bar z, ⟨(noPair_bar F z).mpr hz, by simp⟩, ?_, ?_⟩
  · simpa only [bar_bar] using summary_bar hs
  · rw [bar_length]
    omega

def slots : PathType → Nat
  | .I => 9
  | .O => 6

theorem short_enough {t : PathType} {q : Summary} (h : Realizable t q)
    (hr : q.r ≤ 5)
    (hc : t = .O → ∃ w, Admissible .O w ∧ summary w = q ∧ caps w ≤ 3) :
    ∃ z, Admissible t z ∧ summary z = q ∧ z.length ≤ slots t := by
  cases t with
  | I =>
    obtain ⟨w, hw, rfl⟩ := h
    exact shorten_inner w hw.1 hr
  | O =>
    obtain ⟨w, hw, rfl, cap⟩ := hc rfl
    obtain ⟨z, hz, hs, he, _, hl⟩ := shorten_outer w hw.1
    exact ⟨z, ⟨hz, fun _ => by omega⟩, hs, by change z.length ≤ 6; omega⟩

private def accepts (t : PathType) (q : Summary) (w : Word) : Bool :=
  decide (Chain.Bounded 4 t w ∧ summary w = q)

private theorem test (t : PathType) (q : Summary) (w : Word) :
    accepts t q w = true ↔ Admissible t w ∧ summary w = q := by
  simp [accepts, Chain.bounded_four]

def candidates (t : PathType) (q : Summary) : List Word :=
  (Chain.words (slots t)).filter (accepts t q)

theorem mem_candidates {w : Word} {t : PathType} {q : Summary} :
    w ∈ candidates t q ↔ w.length ≤ slots t ∧ Admissible t w ∧ summary w = q := by
  simp only [candidates, List.mem_filter, Chain.mem_words, test]

/-- Pick a shortest word among all candidates, preserving first occurrence
in the fixed enumeration on ties. -/
def pick (t : PathType) (q : Summary) : Option Word :=
  let ws := candidates t q
  (ws.map List.length).min?.bind fun n => ws.find? (fun w => decide (w.length = n))

def Shortest (t : PathType) (q : Summary) (z : Word) : Prop :=
  Admissible t z ∧ summary z = q ∧ z.length ≤ slots t ∧
  ∀ w, Admissible t w → summary w = q → z.length ≤ w.length

theorem pick_correct {t : PathType} {q : Summary} (h : Realizable t q)
    (hr : q.r ≤ 5)
    (hc : t = .O → ∃ w, Admissible .O w ∧ summary w = q ∧ caps w ≤ 3) :
    ∃ z, pick t q = some z ∧ Shortest t q z := by
  obtain ⟨w, hw, hq, hl⟩ := short_enough h hr hc
  have hm : w ∈ candidates t q := mem_candidates.mpr ⟨hl, hw, hq⟩
  unfold pick
  dsimp only
  cases e : ((candidates t q).map List.length).min? with
  | none =>
    have hn := List.min?_eq_none_iff.mp e
    have : w.length ∈ (candidates t q).map List.length := List.mem_map.mpr ⟨w, hm, rfl⟩
    simp [hn] at this
  | some n =>
    obtain ⟨mem, best⟩ := List.min?_eq_some_iff.mp e
    cases ef : (candidates t q).find? (fun w => decide (w.length = n)) with
    | none =>
      obtain ⟨v, hv, he⟩ := List.mem_map.mp mem
      exact (List.find?_eq_none.mp ef v hv (by simp [he])).elim
    | some z =>
      have hz := mem_candidates.mp (List.mem_of_find?_eq_some ef)
      have hlen : z.length = n := by simpa using List.find?_some ef
      refine ⟨z, by simpa only [Option.bind_some] using ef, hz.2.1, hz.2.2, hz.1, ?_⟩
      intro v hv he
      by_cases hle : v.length ≤ slots t
      · rw [hlen]
        exact best _ (List.mem_map.mpr ⟨v, mem_candidates.mpr ⟨hle, hv, he⟩, rfl⟩)
      · exact Nat.le_trans hz.1 (Nat.le_of_not_le hle)

/-- The two shortest representatives need not be realized together.
Their separate lengths suffice for the fixed-word part of the network. -/
theorem frozen_words (q : State u v) (hq : q.ThreeCapState) :
    ∃ a b, pick q.kind.left q.L = some a ∧ pick q.kind.right q.R = some b ∧
      Shortest q.kind.left q.L a ∧ Shortest q.kind.right q.R b := by
  obtain ⟨a, ha, sa⟩ := pick_correct q.realL q.rotation_bounds.1.2 hq.1
  obtain ⟨b, hb, sb⟩ := pick_correct q.realR q.rotation_bounds.2.2 hq.2
  exact ⟨a,b,ha,hb,sa,sb⟩

end ConvexOrthogonal.Frozen
