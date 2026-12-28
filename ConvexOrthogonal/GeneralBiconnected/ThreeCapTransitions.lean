import ConvexOrthogonal.GeneralBiconnected.Transitions
import ConvexOrthogonal.GeneralBiconnected.ThreeCaps

/-!
# §5.1, `le:closed-transitions`. Restriction to three caps

The word tables below are for fixed compatible port data and child order,
as in `Transitions`. Restrict both the available witnesses and the allowed
queries. At closure only the complement is restricted, in either order.
-/
namespace ConvexOrthogonal.Join
open Table

/-- Domain restriction in addition to the usual admissibility tests. -/
def Types.Three (k : Types) (x : Sides) : Prop :=
  (k.left = .O → caps x.L ≤ 3) ∧ (k.right = .O → caps x.R ≤ 3)

private theorem three_side {t : PathType} {w : Word} {s : Summary}
    (h : Admissible t w) (hs : summary w = s) :
    (t = .O → caps w ≤ 3) ↔
      (t = .O → ∃ v, Admissible .O v ∧ summary v = s ∧ caps v ≤ 3) := by
  constructor
  · intro hc e
    subst t
    exact ⟨w,h,hs,hc rfl⟩
  · intro hc e
    subst t
    obtain ⟨v,hv,he,le⟩ := hc rfl
    have hd : Dominates .O (summary w) (summary v) := by
      rw [hs,he]
      exact Dominates.refl _ _
    exact Nat.le_trans (Compatibility.caps_mono h.1 hv.1 hd) le

/-- The retained word domain depends only on the two summaries. -/
theorem three_state {D : Type} {u v : PoleSpec D} (s : State u v) (x : Sides)
    (h : (types s.kind).Valid x) (hl : summary x.L = s.L) (hr : summary x.R = s.R) :
    (types s.kind).Three x ↔ s.ThreeCapState :=
  and_congr (three_side h.1 hl) (three_side h.2 hr)

theorem Types.Better.three {k : Types} {x q : Sides} (h : k.Better x q) (hq : k.Three q) :
    k.Three x := by
  have monotone {t : PathType} {w v : Word} (i : Improves t w v) (ht : t = .O) :
      caps w ≤ caps v := by
    subst t
    exact Compatibility.caps_mono i.1.1 i.2.1.1 i.2.2
  exact ⟨fun e => Nat.le_trans (monotone h.1 e) (hq.1 e),
    fun e => Nat.le_trans (monotone h.2 e) (hq.2 e)⟩

/-- Entries outside the domain are treated as unavailable. -/
noncomputable def trim (k : Types) (A : Offers) : Offers := by
  classical
  exact fun x => if k.Three x then A x else none

noncomputable def message (k : Types) (A : Offers) : Offers :=
  trim k (relax k (trim k A))

variable {k : Types} {A : Offers} {q : Sides} {i : Nat}

theorem trim_some : trim k A q = some i ↔ k.Three q ∧ A q = some i := by
  unfold trim
  split <;> simp_all

theorem message_at (hq : k.Three q) (A : Offers) : message k A q = relax k A q := by
  apply Option.ext
  intro i
  rw [message, trim_some, and_iff_right hq]
  unfold relax dominance
  have eq : (fun n => ∃ s, k.Better s q ∧ trim k A s = some n) =
      fun n => ∃ s, k.Better s q ∧ A s = some n := by
    funext n
    apply propext
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, (trim_some.mp h).2⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, trim_some.mpr ⟨hs.three hq, h⟩⟩
  rw [eq]

private theorem combine_message (ka kb : Types) (A B : Offers) (test : Sides → Sides → Prop)
    (domain : ∀ a b, test a b → ka.Three a ∧ kb.Three b) :
    combine ka kb (message ka A) (message kb B) test =
      combine ka kb (relax ka A) (relax kb B) test := by
  unfold combine
  apply congrArg minimum
  funext n
  apply propext
  constructor <;> rintro ⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩
  · rw [message_at (domain a b ok).1] at ha
    rw [message_at (domain a b ok).2] at hb
    exact ⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩
  · exact ⟨a,b,i,j,va,vb,ok,by rw [message_at (domain a b ok).1,ha],
      by rw [message_at (domain a b ok).2,hb],rfl⟩

private theorem path_caps {a b : Word} {x : Turn} (h : caps (path a x b) ≤ 3) :
    caps a ≤ 3 ∧ caps b ≤ 3 := by
  unfold path caps at h
  rw [pairs_append, pairs_append] at h
  unfold caps
  omega

theorem series_three (t : PairType) (A B : Offers) (l r : Turn) (q : Sides)
    (hq : (types t).Three q) :
    let k := types t
    let ok := fun a b => k.Better (series a b l r) q
    combine k k (message k A) (message k B) ok = combine k k A B ok := by
  dsimp only
  refine Eq.trans (combine_message _ _ _ _ _ ?_) (series_table t A B l r q)
  intro a b h
  have hp := Types.Better.three h hq
  have hl (e : t.left = .O) := path_caps (a := b.L) (b := a.L) (x := l) (hp.1 e)
  have hr (e : t.right = .O) := path_caps (a := a.R) (b := b.R) (x := r) (hp.2 e)
  exact ⟨⟨fun e => (hl e).2, fun e => (hr e).1⟩,
    ⟨fun e => (hl e).1, fun e => (hr e).2⟩⟩

private theorem parallel_domain {t : PairType} {x y q : Sides}
    (h : (types t).Better (parallel x y) q) (hq : (types t).Three q) :
    (Types.mk t.left .I).Three x ∧ (Types.mk .I t.right).Three y := by
  have hp := h.three hq
  exact ⟨⟨hp.1, by simp⟩, ⟨by simp, hp.2⟩⟩

theorem parallel_three (t : PairType) (A B : Offers) (u v : Turn) (q : Sides)
    (hq : (types t).Three q) :
    let ta : Types := ⟨t.left,.I⟩
    let tb : Types := ⟨.I,t.right⟩
    let ok := fun a b => p2 a b u v ∧ (types t).Better (parallel a b) q
    combine ta tb (message ta A) (message tb B) ok = combine ta tb A B ok := by
  dsimp only
  refine Eq.trans (combine_message _ _ _ _ _ ?_) (parallel_table t A B u v q)
  exact fun _ _ h => parallel_domain h.2 hq

theorem triple_three (t : PairType) (A B C : Offers) (q : Sides)
    (hq : (types t).Three q) :
    triple t (message ⟨t.left,.I⟩ A) (message (types .II) B) (message ⟨.I,t.right⟩ C) q =
      triple t A B C q := by
  refine Eq.trans ?_ (triple_table t A B C q)
  unfold triple
  apply congrArg minimum
  funext n
  apply propext
  have mid (b : Sides) : (types .II).Three b := ⟨by simp [types, PairType.left],
    by simp [types, PairType.right]⟩
  constructor <;> rintro ⟨a,b,c,i,j,m,va,vb,vc,ok,h,ha,hb,hc,rfl⟩
  · rw [message_at (parallel_domain h hq).1] at ha
    rw [message_at (mid b)] at hb
    rw [message_at (parallel_domain h hq).2] at hc
    exact ⟨a,b,c,i,j,m,va,vb,vc,ok,h,ha,hb,hc,rfl⟩
  · exact ⟨a,b,c,i,j,m,va,vb,vc,ok,h,by rw [message_at (parallel_domain h hq).1, ha],
      by rw [message_at (mid b), hb],by rw [message_at (parallel_domain h hq).2, hc],rfl⟩

/-- Opposite closure order, with the right operand exact. -/
theorem closure_table_left (A B : Offers) (ui vi uo vo : Turn) :
    let ta : Types := ⟨.O,.I⟩
    let tb : Types := ⟨.I,.O⟩
    let ok := fun a b => closure a b ui vi uo vo
    combine ta tb (relax ta A) B ok = combine ta tb A B ok := by
  dsimp only
  refine Eq.trans (closure_table (relax ⟨.O,.I⟩ A) B ui vi uo vo).symm ?_
  apply combine_relax
  intro a b x y ha hb h
  exact closure_improves ha.1 ha.2 hb.1 hb.2 h

private theorem witness_message (h : message k A q = some i) :
    ∃ x, k.Better x q ∧ trim k A x = some i :=
  (minimum_some.mp (trim_some.mp h).2).1

private theorem cheaper_message (v : k.Valid q) (h : trim k A q = some i) :
    ∃ j, message k A q = some j ∧ j ≤ i := by
  obtain ⟨j,hj,le⟩ := dominance_le_exact (C := trim k A) (Types.refl v) i ⟨i,h,Nat.le_refl _⟩
  exact ⟨j, trim_some.mpr ⟨(trim_some.mp h).1,hj⟩,le⟩

/-- At closure the real root edge retains the whole table, even when it
contains four caps. The complementary operand alone is trimmed. -/
theorem closure_three (A B : Offers) (ui vi uo vo : Turn) :
    let ta : Types := ⟨.O,.I⟩
    let tb : Types := ⟨.I,.O⟩
    let ok := fun a b => closure a b ui vi uo vo
    (combine ta tb A (message tb B) ok = combine ta tb A (trim tb B) ok) ∧
    (combine ta tb (message ta A) B ok = combine ta tb (trim ta A) B ok) := by
  dsimp only
  constructor <;> apply Table.ext <;> intro n <;> unfold combine <;>
    rw [minimum_below, minimum_below] <;> constructor
  · rintro ⟨_,⟨a,b,i,j,va,_,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨y,hy,hy'⟩ := witness_message hb
    have hx := Types.refl va
    exact ⟨_,⟨a,y,i,j,va,⟨hy.1.1,hy.2.1⟩,closure_improves hx.1 hx.2 hy.1 hy.2 ok,ha,hy',rfl⟩,le⟩
  · rintro ⟨_,⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨j',hj,lj⟩ := cheaper_message vb hb
    exact ⟨_,⟨a,b,i,j',va,vb,ok,ha,hj,rfl⟩,by omega⟩
  · rintro ⟨_,⟨a,b,i,j,_,vb,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨x,hx,hx'⟩ := witness_message ha
    have hy := Types.refl vb
    exact ⟨_,⟨x,b,i,j,⟨hx.1.1,hx.2.1⟩,vb,closure_improves hx.1 hx.2 hy.1 hy.2 ok,hx',hb,rfl⟩,le⟩
  · rintro ⟨_,⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨i',hi,li⟩ := cheaper_message va ha
    exact ⟨_,⟨a,b,i',j,va,vb,ok,hi,hb,rfl⟩,by omega⟩

end ConvexOrthogonal.Join
