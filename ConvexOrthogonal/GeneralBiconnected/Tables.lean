import ConvexOrthogonal.GeneralBiconnected.Compatibility
import ConvexOrthogonal.SeriesParallel.States

/-!
§4.1 `de:state`, §5.1 Tables with Dominance. Costs are natural numbers
with `none` for infinity. The default order on options is not used.
The minimization results allow infinitely many representations and
multiple states for the same representation.
-/

namespace ConvexOrthogonal
namespace Table

abbrev Cost := Option Nat

/-- A finite cost no larger than the threshold. -/
def Below (c : Cost) (n : Nat) : Prop := ∃ k, c = some k ∧ k ≤ n

/-- Extended order with infinity at the top. -/
def Le (c d : Cost) : Prop := ∀ n, Below d n → Below c n

theorem le_some {a b : Nat} : Le (some a) (some b) ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := h b ⟨b, rfl, Nat.le_refl _⟩
    exact (Option.some.inj he).symm ▸ hk
  · rintro h n ⟨k, he, hk⟩
    cases he
    exact ⟨a, rfl, Nat.le_trans h hk⟩

theorem le_infty (c : Cost) : Le c none := by
  rintro n ⟨k, he, _⟩
  contradiction

theorem ext {c d : Cost} (h : ∀ n, Below c n ↔ Below d n) : c = d := by
  cases c <;> cases d
  · rfl
  · rename_i b
    obtain ⟨_, he, _⟩ := (h b).mpr ⟨b, rfl, Nat.le_refl _⟩
    contradiction
  · rename_i a
    obtain ⟨_, he, _⟩ := (h a).mp ⟨a, rfl, Nat.le_refl _⟩
    contradiction
  · exact congrArg some (Nat.le_antisymm (le_some.mp (fun n => (h n).mpr))
      (le_some.mp (fun n => (h n).mp)))

private theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ k, P k ∧ ∀ n, P n → k ≤ n := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := hlt
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_gt (fun hm => hlt ⟨m, hm, hp⟩)⟩

noncomputable def minimum (P : Nat → Prop) : Cost := by
  classical
  exact if h : ∃ n, P n then some (Classical.choose (least h)) else none

theorem minimum_some {P : Nat → Prop} {k : Nat} :
    minimum P = some k ↔ P k ∧ ∀ n, P n → k ≤ n := by
  unfold minimum
  split
  · rename_i h
    have hc := Classical.choose_spec (least h)
    constructor
    · intro he
      cases he
      exact hc
    · intro hk
      exact congrArg some (Nat.le_antisymm (hc.2 k hk.1) (hk.2 _ hc.1))
  · rename_i h
    exact ⟨fun he => (nomatch he), fun hk => (h ⟨k, hk.1⟩).elim⟩

theorem minimum_none {P : Nat → Prop} : minimum P = none ↔ ¬ ∃ n, P n := by
  unfold minimum
  split <;> simp_all

theorem minimum_below {P : Nat → Prop} {n : Nat} :
    Below (minimum P) n ↔ ∃ k, P k ∧ k ≤ n := by
  constructor
  · rintro ⟨k, he, hk⟩
    exact ⟨k, (minimum_some.mp he).1, hk⟩
  · rintro ⟨k, hp, hk⟩
    obtain ⟨m, hm, hm'⟩ := least (P := P) ⟨k, hp⟩
    exact ⟨m, minimum_some.mpr ⟨hm, hm'⟩, Nat.le_trans (hm' _ hp) hk⟩

variable {S A : Type}

/-- Exact table for an arbitrary family of representations. The relation
`hasState` permits several subdivisions of the same outside sector. -/
noncomputable def exactCost (hasState : A → S → Prop) (cost : A → Nat) (q : S) : Cost :=
  minimum (fun n => ∃ a, hasState a q ∧ cost a = n)

/-- Minimum over all states that dominate the requested state. -/
noncomputable def dominance (R : S → S → Prop) (C : S → Cost) (q : S) : Cost :=
  minimum (fun n => ∃ s, R s q ∧ C s = some n)

variable {R : S → S → Prop} {C : S → Cost} {q s : S} {n : Nat}

theorem dominance_below : Below (dominance R C q) n ↔ ∃ s, R s q ∧ Below (C s) n := by
  rw [dominance, minimum_below]
  constructor
  · rintro ⟨k, ⟨s, hs, he⟩, hk⟩
    exact ⟨s, hs, k, he, hk⟩
  · rintro ⟨s, hs, k, he, hk⟩
    exact ⟨k, ⟨s, hs, he⟩, hk⟩

theorem dominance_le_exact (h : R q q) : Le (dominance R C q) (C q) :=
  fun _ hb => dominance_below.mpr ⟨q, h, hb⟩

theorem monotone (ht : ∀ {a b c}, R a b → R b c → R a c) (hs : R s q) :
    Le (dominance R C q) (dominance R C s) := by
  intro n hn
  obtain ⟨p, hp, hb⟩ := dominance_below.mp hn
  exact dominance_below.mpr ⟨p, ht hp hs, hb⟩

theorem idempotent (hr : ∀ q, R q q) (ht : ∀ {a b c}, R a b → R b c → R a c) :
    dominance R (dominance R C) = dominance R C := by
  funext q
  apply ext
  intro n
  constructor
  · intro h
    obtain ⟨s, hs, hb⟩ := dominance_below.mp h
    exact monotone (R := R) (C := C) ht hs n hb
  · exact dominance_le_exact (hr q) n

/-- A finite minimum is attained by a representation of the indicated cost,
and no representation realizing any dominating state is cheaper. -/
theorem witness {hasState : A → S → Prop} {cost : A → Nat} :
    dominance R (exactCost hasState cost) q = some n ↔
      (∃ a s, R s q ∧ hasState a s ∧ cost a = n) ∧
      ∀ a s, R s q → hasState a s → n ≤ cost a := by
  rw [dominance, minimum_some]
  constructor
  · rintro ⟨⟨s, hs, he⟩, hl⟩
    obtain ⟨⟨a, ha, hc⟩, _⟩ := minimum_some.mp he
    refine ⟨⟨a, s, hs, ha, hc⟩, ?_⟩
    intro b t ht hb
    have hfin : Below (exactCost hasState cost t) (cost b) :=
      minimum_below.mpr ⟨cost b, ⟨b, hb, rfl⟩, Nat.le_refl _⟩
    obtain ⟨m, hm, hmb⟩ := hfin
    exact Nat.le_trans (hl m ⟨t, ht, hm⟩) hmb
  · rintro ⟨⟨a, s, hs, ha, hc⟩, hl⟩
    constructor
    · refine ⟨s, hs, minimum_some.mpr ⟨⟨a, ha, hc⟩, ?_⟩⟩
      rintro _ ⟨b, hb, rfl⟩
      exact hl b s hs hb
    · rintro m ⟨t, ht, hm⟩
      obtain ⟨⟨b, hb, rfl⟩, _⟩ := minimum_some.mp hm
      exact hl b t ht hb

theorem unreachable {hasState : A → S → Prop} {cost : A → Nat} :
    dominance R (exactCost hasState cost) q = none ↔
      ¬ ∃ a s, R s q ∧ hasState a s := by
  rw [dominance, minimum_none]
  constructor
  · rintro h ⟨a, s, hs, ha⟩
    have hfin : Below (exactCost hasState cost s) (cost a) :=
      minimum_below.mpr ⟨cost a, ⟨a, ha, rfl⟩, Nat.le_refl _⟩
    obtain ⟨n, hn, _⟩ := hfin
    exact h ⟨n, s, hs, hn⟩
  · rintro h ⟨n, s, hs, he⟩
    obtain ⟨⟨a, ha, _⟩, _⟩ := minimum_some.mp he
    exact h ⟨a, s, hs, ha⟩

/-- An executable entry computation when given an exhaustive list of states
and a decidable dominance relation. -/
def scan (R : S → S → Prop) [DecidableRel R] (C : S → Cost) (xs : List S) (q : S) : Cost :=
  (xs.filterMap (fun s => if R s q then C s else none)).min?

theorem scan_correct [DecidableRel R] (xs : List S) (all : ∀ s, s ∈ xs) :
    scan R C xs q = dominance R C q := by
  apply Option.ext
  intro a
  rw [scan, List.min?_eq_some_iff, dominance, minimum_some]
  have hmem (b : Nat) :
      b ∈ xs.filterMap (fun s => if R s q then C s else none) ↔ ∃ s, R s q ∧ C s = some b := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨s, _, h⟩
      split at h
      · exact ⟨s, by assumption, h⟩
      · contradiction
    · rintro ⟨s, hs, hc⟩
      exact ⟨s, all s, by simp [hs, hc]⟩
  simp only [hmem]

end Table

namespace State
variable {D : Type} {u v : PoleSpec D}

def DominatesState (s q : State u v) : Prop :=
  s.portU = q.portU ∧ s.portV = q.portV ∧ s.kind = q.kind ∧
  Dominates s.kind.left s.L q.L ∧ Dominates s.kind.right s.R q.R

theorem dominates_refl (s : State u v) : s.DominatesState s :=
  ⟨rfl, rfl, rfl, Dominates.refl _ _, Dominates.refl _ _⟩

theorem dominates_trans {s q p : State u v} (h : s.DominatesState q) (g : q.DominatesState p) :
    s.DominatesState p := by
  obtain ⟨hu, hv, hk, hl, hr⟩ := h
  obtain ⟨gu, gv, gk, gl, gr⟩ := g
  rw [← hk] at gl gr
  exact ⟨hu.trans gu, hv.trans gv, hk.trans gk, hl.trans gl, hr.trans gr⟩

/-- Non-root states retained by §5.1. -/
def ThreeCapState (q : State u v) : Prop :=
  (q.kind.left = .O → ∃ w, Admissible .O w ∧ summary w = q.L ∧ caps w ≤ 3) ∧
  (q.kind.right = .O → ∃ w, Admissible .O w ∧ summary w = q.R ∧ caps w ≤ 3)

theorem three_cap_of_dominates {s q : State u v}
    (h : s.DominatesState q) (hq : q.ThreeCapState) : s.ThreeCapState := by
  obtain ⟨_, _, hk, hl, hr⟩ := h
  constructor
  · intro hleft
    obtain ⟨w, hw, hwq, hc⟩ := hq.1 (hk ▸ hleft)
    obtain ⟨z, hz, hzs⟩ := s.realL
    rw [hleft] at hz
    rw [hleft, ← hwq, ← hzs] at hl
    exact ⟨z, hz, hzs, Nat.le_trans (Compatibility.caps_mono hz.1 hw.1 hl) hc⟩
  · intro hright
    obtain ⟨w, hw, hwq, hc⟩ := hq.2 (hk ▸ hright)
    obtain ⟨z, hz, hzs⟩ := s.realR
    rw [hright] at hz
    rw [hright, ← hwq, ← hzs] at hr
    exact ⟨z, hz, hzs, Nat.le_trans (Compatibility.caps_mono hz.1 hw.1 hr) hc⟩

noncomputable def dominanceTable (C : State u v → Table.Cost) : State u v → Table.Cost :=
  Table.dominance DominatesState C

theorem dominance_idempotent (C : State u v → Table.Cost) :
    dominanceTable (dominanceTable C) = dominanceTable C :=
  Table.idempotent dominates_refl dominates_trans

end State
end ConvexOrthogonal

