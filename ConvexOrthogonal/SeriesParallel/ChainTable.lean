import ConvexOrthogonal.SeriesParallel.ChainWords

/-!
# §4.2, exact table of a chain (`le:23`)

`entry` computes one exact cost. Its option type uses none for infinity.
The proof of minimality compares it with all assignments, even those with
arbitrarily many bends. The size of the candidate list is independent of
the number of internal vertices.
-/
namespace ConvexOrthogonal.Chain
open Letter

def words : Nat → List Word
  | 0 => [[]]
  | j+1 => [] :: ((words j).map (T :: ·) ++ (words j).map (F :: ·))

theorem mem_words (j : Nat) (w : Word) : w ∈ words j ↔ w.length ≤ j := by
  induction j generalizing w with
  | zero => simp [words]
  | succ j ih =>
    cases w with
    | nil => simp [words]
    | cons x w => cases x <;> simp [words, ih]

theorem words_count (j : Nat) : (words j).length + 1 = 2 ^ (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [words, List.length_cons, List.length_append, List.length_map]
    omega

variable {D : Type} {u v : PoleSpec D}

def costs (k n : Nat) (s : State u v) : List Nat :=
  ((words (k+3)).filter (fun w => decide (Accepts k s w))).map (fun w => w.length - n)

def entry (k n : Nat) (s : State u v) : Option Nat := (costs k n s).min?

variable {s : State u v} {k n c : Nat}

theorem mem_costs : c ∈ costs k n s ↔
    ∃ w, Accepts k s w ∧ w.length ≤ k+3 ∧ w.length - n = c := by
  simp only [costs, List.mem_map, List.mem_filter, mem_words, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨hl, hw⟩, hc⟩
    exact ⟨w, hw, hl, hc⟩
  · rintro ⟨w, hw, hl, hc⟩
    exact ⟨w, ⟨hl, hw⟩, hc⟩

theorem entry_none (hu : u.inside.length = 1) (hv : v.inside.length = 1) :
    entry k n s = none ↔ ¬∃ a, Realizes k n s a := by
  rw [entry, List.min?_eq_none_iff]
  constructor
  · rintro e ⟨a, ha⟩
    obtain ⟨w, hw, hl, _⟩ := ha.shorten
    have hm : w.length - n ∈ costs k n s := mem_costs.mpr ⟨w, hw, hl, rfl⟩
    simp [e] at hm
  · intro hn
    cases e : costs k n s with
    | nil => rfl
    | cons c cs =>
      obtain ⟨w, hw, _, _⟩ := mem_costs.mp (show c ∈ costs k n s by simp [e])
      obtain ⟨a, ha, _⟩ := hw.realize hu hv n
      exact (hn ⟨a, ha⟩).elim

theorem entry_some (hu : u.inside.length = 1) (hv : v.inside.length = 1) :
    entry k n s = some c ↔
      (∃ a, Realizes k n s a ∧ a.cost = c) ∧ (∀ a, Realizes k n s a → c ≤ a.cost) := by
  rw [entry, List.min?_eq_some_iff]
  constructor
  · rintro ⟨h, best⟩
    obtain ⟨w, hw, _, rfl⟩ := mem_costs.mp h
    obtain ⟨a, ha, _, hc⟩ := hw.realize hu hv n
    refine ⟨⟨a, ha, hc⟩, ?_⟩
    intro b hb
    obtain ⟨v, hv, hl, hle⟩ := hb.shorten
    exact Nat.le_trans (best _ (mem_costs.mpr ⟨v, hv, hl, rfl⟩)) hle
  · rintro ⟨⟨a, ha, rfl⟩, best⟩
    have lb : ∀ b ∈ costs k n s, a.cost ≤ b := by
      intro b h
      obtain ⟨w, hw, _, rfl⟩ := mem_costs.mp h
      obtain ⟨a', ha', _, hc⟩ := hw.realize hu hv n
      rw [← hc]
      exact best _ ha'
    obtain ⟨w, hw, hl, le⟩ := ha.shorten
    have hm : w.length - n ∈ costs k n s := mem_costs.mpr ⟨w, hw, hl, rfl⟩
    exact ⟨(Nat.le_antisymm le (lb _ hm)) ▸ hm, lb⟩

/-- Attainment by short words, not just the value of the minimum. -/
theorem le_23_short_optimum (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (h : ∃ a, Realizes 4 n s a) :
    ∃ a, Realizes 4 n s a ∧ a.left.length ≤ 7 ∧ a.right.length ≤ 7 ∧
      ∀ b, Realizes 4 n s b → a.cost ≤ b.cost := by
  cases e : entry 4 n s with
  | none => exact ((entry_none hu hv).mp e h).elim
  | some c =>
    obtain ⟨w, hw, hl, hc⟩ := mem_costs.mp (List.min?_eq_some_iff.mp e).1
    obtain ⟨a, ha, he, cost⟩ := hw.realize hu hv n
    have hvalid := ha.2.1
    refine ⟨a, ha, by rw [he]; exact hl, ?_, ?_⟩
    · rw [Assignment.right_eq hvalid, he, bar_length]
      exact hl
    · rw [cost, hc]
      exact ((entry_some hu hv).mp e).2

end ConvexOrthogonal.Chain
