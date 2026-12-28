import ConvexOrthogonal.SeriesParallel.ChainWords

/-!
# §5.2, Chain gadgets (`le:lens-gadgets`, chain case)

A gadget is described by its sequence of left sectors. Every degree-two
vertex has a unique opposite sector by `Assignment.sector_iff`. The real
gadget has six slots. The conversion and cost lemmas also hold for other
slot counts and for arbitrary nonminimal placements returned by a flow.
-/
namespace ConvexOrthogonal.Chain.Gadget

open Assignment

/-- Sectors on the reverse traversal. -/
def opposite (g : Entries) : Entries := g.reverse.map (Option.map Letter.flip)

theorem opposite_word (g : Entries) : strip (opposite g) = bar (strip g) := by
  simp [strip, opposite, bar, List.filterMap_map, List.map_filterMap,
    List.filterMap_reverse, Function.comp_def]

/-- At the first min(n, length) positions a turn is free. Remaining
positions are virtual, and each non-flat one is charged once. -/
def charge (n : Nat) (g : Entries) : Nat := (strip (g.drop n)).length

/-- Read the first n positions as vertex sectors, padding with flats
when n exceeds the number of slots. Remaining turns are bends. -/
def restore : Nat → Entries → Assignment
  | 0, g => .last (strip g)
  | n+1, [] => .step [] none none (restore n [])
  | n+1, x::g => .step [] x (x.map Letter.flip) (restore n g)

theorem restore_spec (n : Nat) (g : Entries) :
    (restore n g).vertices = n ∧ (restore n g).Valid ∧
    (restore n g).left = strip g ∧ (restore n g).cost = charge n g := by
  induction n generalizing g with
  | zero => simp [restore, vertices, Valid, left, cost, charge]
  | succ n ih =>
    cases g with
    | nil =>
      obtain ⟨hv, ha, hl, hc⟩ := ih []
      simp [restore, vertices, hv, Valid, sector_iff, ha, left, hl, cost, hc, charge]
    | cons x g =>
      obtain ⟨hv, ha, hl, hc⟩ := ih g
      cases x <;> simp [restore, vertices, hv, Valid, sector_iff, ha, left, hl, cost, hc,
        charge, strip]

/-- No cancellation, greedy-placement assumption or shortening is needed
for the gadget-to-chain conversion. -/
theorem restore_exact (n : Nat) (g : Entries) :
    ∃ a : Assignment, a.vertices = n ∧ a.Valid ∧ a.left = strip g ∧
      a.right = strip (opposite g) ∧ a.cost = charge n g := by
  obtain ⟨hv, ha, hl, hc⟩ := restore_spec n g
  exact ⟨restore n g, hv, ha, hl, by rw [right_eq ha, hl, opposite_word], hc⟩

theorem lower_bound (n : Nat) (g : Entries) : (strip g).length - n ≤ charge n g := by
  obtain ⟨hv, _, hl, hc⟩ := restore_spec n g
  simpa only [hv, hl, hc] using (restore n g).lower_bound

/-- Write turns in the first slots and then pad with flats. -/
def fill (k : Nat) (w : Word) : Entries :=
  w.map some ++ List.replicate (k - w.length) none

@[simp] theorem strip_fill (k : Nat) (w : Word) : strip (fill k w) = w := by
  simp [strip, fill, List.filterMap_map]

theorem charge_fill (n k : Nat) (w : Word) : charge n (fill k w) = w.length - n := by
  simp only [charge, fill, List.drop_append, ← List.map_drop, List.drop_replicate]
  simp [strip, List.filterMap_map, -List.map_drop]

/-- At fixed word the gadget has the same minimum as the chain whenever
the word fits in the slots. -/
theorem realize (n k : Nat) (w : Word) (h : w.length ≤ k) :
    ∃ g : Entries, g.length = k ∧ strip g = w ∧ strip (opposite g) = bar w ∧
      charge n g = w.length - n := by
  refine ⟨fill k w, ?_, strip_fill k w, by rw [opposite_word, strip_fill], charge_fill ..⟩
  simp [fill]
  omega

variable {D : Type} {u v : PoleSpec D}

/-- `le:lens-gadgets`, chain case. Equivalence at every cost threshold gives
both feasibility and equality of the optima, including infeasible states.
The cap restriction is applied to the outer side only. -/
theorem le_lens_gadgets_chain (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (s : State u v) (n b : Nat) :
    (∃ g : Entries, g.length = 6 ∧ Accepts 3 s (strip g) ∧ charge n g ≤ b) ↔
    ∃ a : Assignment, Realizes 3 n s a ∧ a.cost ≤ b := by
  constructor
  · rintro ⟨g, _, h, le⟩
    obtain ⟨a, hn, ha, hl, hr, hc⟩ := restore_exact n g
    refine ⟨a, ⟨hn, ha, port_match _ hu, port_match _ hv, ?_⟩, hc ▸ le⟩
    rw [hl, hr, opposite_word]
    exact h
  · rintro ⟨a, ha, le⟩
    obtain ⟨w, hw, hl, hc⟩ := ha.shorten
    obtain ⟨g, hg, he, _, cost⟩ := realize n 6 w hl
    exact ⟨g, hg, he ▸ hw, by omega⟩

end ConvexOrthogonal.Chain.Gadget
