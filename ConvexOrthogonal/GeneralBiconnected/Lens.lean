import ConvexOrthogonal.SeriesParallel.States
import ConvexOrthogonal.PlaneGraphs.Angular
import ConvexOrthogonal.Preliminaries.Reversal

/-!
§5.2, `obs:forced-sectors` and the counting part of `le:intrinsic-lens`.
The arguments use a pair of boundary words and the actual incidence blocks
at both poles. The incidence and stem conditions must still be obtained from
an R-skeleton. Realization-preserving local moves are separate from counting.
-/

namespace ConvexOrthogonal
namespace Lens
open Letter

variable {D : Type} {p u v : PoleSpec D}

private theorem ones {xs : List Nat} (hp : ∀ x ∈ xs, 0 < x)
    (he : xs.sum ≤ xs.length) : ∀ x ∈ xs, x = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hp a (by simp)
    have ht : ∀ x ∈ xs, 0 < x := fun x hx => hp x (by simp [hx])
    rw [List.sum_cons, List.length_cons] at he
    have hu := ih ht (by omega)
    have hs : xs.sum = xs.length := by
      have hm : xs.map id = xs.map (fun _ => 1) := List.map_congr_left hu
      simp only [List.map_id, List.map_const'] at hm
      conv => lhs; rw [hm]
      simp
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · omega
    · exact hu x hx

/-- `obs:forced-sectors`, local statement. Two distinct outside incidences
suffice, independently of the size of the rest of the graph. -/
theorem forced_sectors (r : PortRecord p) (hout : 2 ≤ p.outside.length) :
    1 ≤ p.inside.length ∧ p.inside.length ≤ 2 ∧
    (p.inside.length = 2 → r.order.length = 4 ∧ ∀ x ∈ r.sectors, x = 1) := by
  have hi := List.length_pos_iff.mpr p.inside_ne
  have he := r.order_perm.length_eq
  rw [List.length_append] at he
  have hb := r.degree_le_four
  refine ⟨hi, by omega, ?_⟩
  intro hn
  refine ⟨by omega, ones r.positive ?_⟩
  rw [r.total, r.sizes]
  change 4 ≤ r.order.length
  omega

/-- Reading from a pole through a path of degree-two vertices until the first
branch, the two sides of the path contribute opposite words. The two sectors
incident to the path at the branch leave a positive angle to the other sectors. -/
def HasStem (incoming outgoing : Word) : Prop :=
  ∃ (i o h : Word) (a b : Option Letter), sectorSize a + sectorSize b < 4 ∧
    incoming = i ++ a.toList ++ bar h ∧ outgoing = h ++ b.toList ++ o

theorem stem_turn {incoming outgoing : Word} (h : HasStem incoming outgoing) :
    incoming.getLast? = some T ∨ outgoing.head? = some T := by
  obtain ⟨i, o, h, a, b, hab, rfl, rfl⟩ := h
  cases h with
  | cons x xs =>
    cases x with
    | T => exact .inr rfl
    | F => left; simp [List.getLast?_append, bar, Letter.flip]
  | nil =>
    have ht : a = some T ∨ b = some T := by
      revert hab
      match a, b with
      | none, none | none, some .T | none, some .F
      | some .T, none | some .T, some .T | some .T, some .F
      | some .F, none | some .F, some .T | some .F, some .F => decide
    rcases ht with rfl | rfl
    · left; simp [bar, List.getLast?_append]
    · exact .inr rfl

/-- Rows of the table in `le:intrinsic-lens`, using the actual summaries
of the paper's one- and two-letter abbreviations. -/
def listed : Nat → Nat → List (Summary × Summary)
  | 1, 1 => [(summary [T], summary [F]), (summary [F], summary [T]),
      (summary [T,F], summary [T,F]), (summary [F,T], summary [F,T])]
  | 2, 1 => [(summary [F], summary [F,T]), (summary [T,F], summary [F])]
  | 1, 2 => [(summary [F], summary [T,F]), (summary [F,T], summary [F])]
  | 2, 2 => [(summary [F], summary [F])]
  | _, _ => []

private def mark (a : Option Letter) : Int := if a = some T then 1 else 0

private theorem mark_nonneg (a : Option Letter) : 0 ≤ mark a := by
  unfold mark
  split <;> omega

private theorem end_count (w : Word) (h : NoPair F w) :
    rot w + 1 = mark w.head? + mark w.getLast? + (pairs T T w : Int) +
      (if w = [] then 1 else 0) := by
  by_cases hw : w = []
  · subst w; decide
  · have := linear_identity w hw
    change caps w = 0 at h
    rw [ite_eq_right hw]
    unfold mark
    omega

private theorem pole_lower (d : Nat) (hd : 1 ≤ d) (i o : Word) (h : d = 1 → HasStem i o) :
    2 - (d : Int) ≤ mark i.getLast? + mark o.head? := by
  have hi := mark_nonneg i.getLast?
  have ho := mark_nonneg o.head?
  by_cases he : d = 1
  · rcases stem_turn (h he) with h | h <;> rw [h] <;> simp only [mark, ite_true] at * <;> omega
  · omega

private def alt (a b : Letter) : Summary :=
  ⟨mark (some a) + mark (some b) - 1, some a, some b⟩

private theorem classify (du dv : Nat) (a b c d : Letter)
    (hu : 1 ≤ du) (hv : 1 ≤ dv)
    (heu : 2 - (du : Int) = mark (some b) + mark (some c))
    (hev : 2 - (dv : Int) = mark (some d) + mark (some a)) :
    (alt a b, alt c d) ∈ listed du dv := by
  have hu' : du = (2 - (mark (some b) + mark (some c))).toNat := by omega
  have hv' : dv = (2 - (mark (some d) + mark (some a))).toNat := by omega
  subst du dv
  clear heu hev
  revert hu hv
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem to_alt (w : Word) (hw : w ≠ []) (hn : NoPair F w) (ht : NoPair T w) :
    ∃ a b, w.head? = some a ∧ w.getLast? = some b ∧ summary w = alt a b := by
  have hf := List.head?_eq_some_head hw
  have hl := List.getLast?_eq_some_getLast hw
  have h := end_count w hn
  rw [ite_eq_right hw, hf, hl] at h
  unfold NoPair at ht
  refine ⟨_, _, hf, hl, ?_⟩
  simp only [summary, hf, hl, alt, Summary.mk.injEq, and_self, and_true]
  omega

/-- `le:intrinsic-lens`, counting argument for unrestricted word lengths.
The paths are read L from v to u and R from u to v. -/
theorem necessary (s : State u v) (L R : Word)
    (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
    (hu₁ : u.inside.length = 1 → HasStem L R) (hv₁ : v.inside.length = 1 → HasStem R L)
    (hl : NoPair F L) (hr : NoPair F R) (hL : summary L = s.L) (hR : summary R = s.R) :
    L ≠ [] ∧ R ≠ [] ∧ NoPair T L ∧ NoPair T R ∧
    s.portU.alpha + u.inside.length = 5 ∧ s.portV.alpha + v.inside.length = 5 ∧
    (s.L, s.R) ∈ listed u.inside.length v.inside.length := by
  have hu' := (forced_sectors s.portU hu).1
  have hv' := (forced_sectors s.portV hv).1
  have au := s.portU.alpha_upper
  have av := s.portV.alpha_upper
  have he := s.balance
  rw [← hL, ← hR] at he
  simp only [summary] at he
  have h₁ := pole_lower _ hu' L R hu₁
  have h₂ := pole_lower _ hv' R L hv₁
  have h₃ := end_count L hl
  have h₄ := end_count R hr
  have el : L ≠ [] := by intro h; rw [ite_eq_left h] at h₃; split at h₄ <;> omega
  have er : R ≠ [] := by intro h; rw [ite_eq_left h] at h₄; split at h₃ <;> omega
  rw [ite_eq_right el] at h₃
  rw [ite_eq_right er] at h₄
  have tl : NoPair T L := by unfold NoPair; omega
  have tr : NoPair T R := by unfold NoPair; omega
  refine ⟨el, er, tl, tr, by omega, by omega, ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := to_alt L el hl tl
  obtain ⟨c, d, hc, hd, hcd⟩ := to_alt R er hr tr
  rw [← hL, ← hR, hab, hcd]
  apply classify _ _ _ _ _ _ hu' hv'
  · rw [← hb, ← hc]; omega
  · rw [← hd, ← ha]; omega

end Lens
end ConvexOrthogonal

