import ConvexOrthogonal.GeneralBiconnected.ChainGadget
import ConvexOrthogonal.GeneralBiconnected.Tables
import ConvexOrthogonal.SeriesParallel.ChainTable

/-!
# §§4.2, 5.1–5.3. Exact and dominance tables for chains

The executable exact table computed by enumeration agrees with the
minimum over all assignments. At a three-cap query, first restricting
the table to three caps gives exactly the same dominance cost. A
six-vertex gadget then suffices for every cost threshold.
-/
namespace ConvexOrthogonal.Chain
variable {D : Type} {u v : PoleSpec D} {s q : State u v} {k n b : Nat}

theorem entry_below (hu : u.inside.length = 1) (hv : v.inside.length = 1) :
    Table.Below (entry k n s) b ↔ ∃ a, Realizes k n s a ∧ a.cost ≤ b := by
  constructor
  · rintro ⟨c, he, le⟩
    obtain ⟨a, ha, hc⟩ := ((entry_some hu hv).mp he).1
    exact ⟨a, ha, hc ▸ le⟩
  · rintro ⟨a, ha, le⟩
    cases he : entry k n s with
    | none => exact ((entry_none hu hv).mp he ⟨a, ha⟩).elim
    | some c =>
      exact ⟨c, rfl, Nat.le_trans (((entry_some hu hv).mp he).2 a ha) le⟩

theorem entry_exactCost (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (k n : Nat) (s : State u v) :
    entry k n s = Table.exactCost (fun a s => Realizes k n s a) Assignment.cost s := by
  apply Table.ext
  intro b
  rw [entry_below hu hv, Table.exactCost, Table.minimum_below]
  constructor
  · rintro ⟨a, ha, le⟩
    exact ⟨_, ⟨a, ha, rfl⟩, le⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, le⟩
    exact ⟨a, ha, le⟩

private theorem three_of_summary {t : PathType} {w : Word} {z : Summary}
    (hw : Admissible t w) (hs : summary w = z)
    (hz : t = .O → ∃ v, Admissible .O v ∧ summary v = z ∧ caps v ≤ 3) : Bounded 3 t w := by
  refine ⟨hw, ?_⟩
  rintro rfl
  obtain ⟨v, hv, he, le⟩ := hz rfl
  have hd : Dominates .O (summary w) (summary v) := by
    rw [hs, he]
    exact Dominates.refl _ _
  exact Nat.le_trans (Compatibility.caps_mono hw.1 hv.1 hd) le

/-- At a retained state the admissible assignments do not depend on
whether the three-cap restriction is enforced again. -/
theorem three_iff_four (hs : s.ThreeCapState) (a : Assignment) :
    Realizes 3 n s a ↔ Realizes 4 n s a := by
  constructor
  · rintro ⟨hn, ha, hu, hv, hl, hr, hL, hR⟩
    exact ⟨hn, ha, hu, hv, (bounded_four ..).mpr hl.1,
      (bounded_four ..).mpr hr.1, hL, hR⟩
  · rintro ⟨hn, ha, hu, hv, hl, hr, hL, hR⟩
    exact ⟨hn, ha, hu, hv, three_of_summary hl.1 hL hs.1,
      three_of_summary hr.1 hR hs.2, hL, hR⟩

theorem dominance_below (hu : u.inside.length = 1) (hv : v.inside.length = 1) :
    Table.Below (State.dominanceTable (entry k n) q) b ↔
      ∃ s : State u v, ∃ a, s.DominatesState q ∧ Realizes k n s a ∧ a.cost ≤ b := by
  rw [State.dominanceTable, Table.dominance_below]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨a, ha, le⟩ := (entry_below hu hv).mp h
    exact ⟨s, a, hs, ha, le⟩
  · rintro ⟨s, a, hs, ha, le⟩
    exact ⟨s, hs, (entry_below hu hv).mpr ⟨a, ha, le⟩⟩

/-- The non-root restriction in §5.1 is lossless at any allowed query. -/
theorem dominance_restrict (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (hq : q.ThreeCapState) (n : Nat) :
    State.dominanceTable (entry 3 n) q = State.dominanceTable (entry 4 n) q := by
  apply Table.ext
  intro b
  rw [dominance_below hu hv, dominance_below hu hv]
  constructor
  · rintro ⟨s, a, hs, ha, le⟩
    exact ⟨s, a, hs, (three_iff_four (State.three_cap_of_dominates hs hq) a).mp ha, le⟩
  · rintro ⟨s, a, hs, ha, le⟩
    exact ⟨s, a, hs, (three_iff_four (State.three_cap_of_dominates hs hq) a).mpr ha, le⟩

/-- `le:lens-gadgets`, chain case, over the whole dominance table including
the possibility of infinite cost. The threshold b is arbitrary. -/
theorem dominance_gadget (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (hq : q.ThreeCapState) (n b : Nat) :
    Table.Below (State.dominanceTable (entry 4 n) q) b ↔
      ∃ s : State u v, ∃ g : Entries, s.DominatesState q ∧ g.length = 6 ∧
        Accepts 3 s (strip g) ∧ Gadget.charge n g ≤ b := by
  rw [← dominance_restrict hu hv hq n, dominance_below hu hv]
  constructor
  · rintro ⟨s, a, hs, ha, le⟩
    obtain ⟨g, hg, ok, hle⟩ := (Gadget.le_lens_gadgets_chain hu hv s n b).mpr ⟨a, ha, le⟩
    exact ⟨s, g, hs, hg, ok, hle⟩
  · rintro ⟨s, g, hs, hg, ok, hle⟩
    obtain ⟨a, ha, le⟩ := (Gadget.le_lens_gadgets_chain hu hv s n b).mp ⟨g, hg, ok, hle⟩
    exact ⟨s, a, hs, ha, le⟩

end ConvexOrthogonal.Chain
