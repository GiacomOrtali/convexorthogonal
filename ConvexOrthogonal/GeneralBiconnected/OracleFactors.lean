import ConvexOrthogonal.GeneralBiconnected.OracleLayout
import ConvexOrthogonal.GeneralBiconnected.ThreeCaps

/-! §5.3, sec:oracle-children. The two sides of each represented child
are individual atoms. A cap inside a child is also present in the
parent. With all children represented by atoms, selecting the eligible
ones with at least one cap suffices, and there are at most three. -/
namespace ConvexOrthogonal.Oracle
open Common
variable {D K E : Type} {u v : PoleSpec (Dart E)}

def Positioned (C : K → Child E) (s : Requests C) := ∀ k,
  (s k).portU = (C k).portU ∧ (s k).portV = (C k).portV ∧ (s k).kind = (C k).role

theorem Fits.positioned {C : K → Child E} {s : Requests C} (h : Fits C s) :
    Positioned C s := fun k => ⟨(h k).1,(h k).2.1,(h k).2.2.1⟩

theorem factor {xs : List (Atom D K)} {x : Atom D K} (h : x ∈ xs)
    (r : D → Option Letter) (W : Words K) :
    List.IsInfix (fragment r W x) (xs.map (fragment r W)).flatten := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨(a.map (fragment r W)).flatten, (b.map (fragment r W)).flatten,
    by simp [List.append_assoc]⟩

namespace Layout
variable (A : Layout D K E) (q : State u v)

def outside : List (Atom D K) :=
  match q.kind with
  | .II => []
  | .OI => A.left
  | .IO => A.right

variable {A q} {r : D → Option Letter} {W : Words K} {s : Requests A.child}
  {z : K → Item E}

theorem Indexed.outside_iff (h : A.Indexed q) (k : K) (b : Bank) :
    Sum.inr (k,b) ∈ A.outside q ↔ kind (roles A.child k) b = .O := by
  have l := h.types (A.leftRow q) List.mem_cons_self k b
  have t := h.types (A.rightRow q) (List.mem_cons_of_mem _ List.mem_cons_self) k b
  change Sum.inr (k,b) ∈ A.left → kind _ _ = q.kind.left at l
  change Sum.inr (k,b) ∈ A.right → kind _ _ = q.kind.right at t
  constructor
  · intro hm
    cases e : q.kind <;> simp only [outside,e] at hm
    · contradiction
    · rw [t hm,e]; rfl
    · rw [l hm,e]; rfl
  · intro eq
    have mem : Sum.inr (k,b) ∈ A.inventory := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨k,h.all k,by cases b <;> simp⟩
    obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp (h.corners.mem_iff.mpr mem)
    have ty := (h.types a ma k b m).symm.trans eq
    rcases List.mem_cons.mp ma with rfl | ma
    · change q.kind.left = .O at ty
      cases e : q.kind <;> simp [e,PairType.left] at ty
      simp only [outside,e]
      exact m
    rcases List.mem_cons.mp ma with rfl | ma
    · change q.kind.right = .O at ty
      cases e : q.kind <;> simp [e,PairType.right] at ty
      simp only [outside,e]
      exact m
    rcases List.mem_append.mp ma with hm | hm <;>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm <;> contradiction

theorem Checks.outside_caps (ok : A.Checks q r W) (h : A.Indexed q) :
    caps ((A.outside q).map (fragment r W)).flatten ≤ 3 := by
  obtain ⟨a,b,_⟩ := ok.sides h
  cases e : q.kind <;> simp only [outside,e]
  · exact Nat.zero_le _
  · exact b.2 (by rw [e]; rfl)
  · exact a.2 (by rw [e]; rfl)

theorem Checks.child_caps (ok : A.Checks q r W) (h : A.Indexed q) (k : K) (b : Bank)
    (t : kind (roles A.child k) b = .O) : caps (W k b) ≤ 3 :=
  Nat.le_trans (caps_infix_le (factor ((h.outside_iff k b).mpr t) r W)) (ok.outside_caps h)

/-- The three-cap domain on child states follows from the parent's
query. No extra bound is assumed about the given child witnesses. -/
theorem Checks.fits (ok : A.Checks q r (actual z)) (h : A.Indexed q)
    (pos : Positioned A.child s) (real : Supplies A.child s z) : Fits A.child s := by
  intro k
  obtain ⟨u,v,ty⟩ := pos k
  obtain ⟨_,hk,hl,hr,_⟩ := real k
  refine ⟨u,v,ty,?_,?_⟩
  · intro e
    refine ⟨(z k).2.L,?_,hl,ok.child_caps h k .left ?_⟩
    · rw [← e,← hk]; exact (z k).2.left_ok
    · rw [ty] at e; exact e
  · intro e
    refine ⟨(z k).2.R,?_,hr,ok.child_caps h k .right ?_⟩
    · rw [← e,← hk]; exact (z k).2.right_ok
    · rw [ty] at e; exact e

/-- Apply with eligibility equal to “non-chain, away from both poles”.
The two sides of a single child cannot both have type O. -/
def selected (W : Words K) (eligible : K → Bool) : Atom D K → Option K
  | .inl _ => none
  | .inr (k,b) => if eligible k ∧ 0 < caps (W k b) then some k else none

def extra (A : Layout D K E) (q : State u v) (W : Words K) (eligible : K → Bool) :=
  (A.outside q).filterMap (selected W eligible)

theorem Indexed.extra_iff (h : A.Indexed q) (W : Words K) (eligible : K → Bool) (k : K) :
    k ∈ A.extra q W eligible ↔ eligible k ∧
      ∃ b, kind (roles A.child k) b = .O ∧ 0 < caps (W k b) := by
  rw [extra,List.mem_filterMap]
  constructor
  · rintro ⟨d|⟨j,b⟩,hm,e⟩
    · contradiction
    · simp [selected] at e
      obtain ⟨⟨el,cap⟩,rfl⟩ := e
      exact ⟨el,b,(h.outside_iff _ _).mp hm,cap⟩
  · rintro ⟨el,b,ty,cap⟩
    exact ⟨.inr (k,b),(h.outside_iff _ _).mpr ty,by simp [selected,el,cap]⟩

private theorem selected_le (xs : List (Atom D K)) (eligible : K → Bool)
    (r : D → Option Letter) (W : Words K) :
    (xs.filterMap (selected W eligible)).length ≤
      (xs.map (fragment r W)).countP (fun w => decide (0 < caps w)) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filterMap_cons,List.map_cons,List.countP_cons]
    rcases x with d | ⟨k,b⟩
    · simp only [selected]; omega
    · by_cases cap : 0 < caps (W k b) <;> cases el : eligible k <;>
        simp [selected,fragment,el,cap] at ih ⊢ <;> omega

theorem Checks.three (ok : A.Checks q r W) (h : A.Indexed q) (eligible : K → Bool) :
    (A.extra q W eligible).length ≤ 3 :=
  Nat.le_trans (selected_le _ eligible r W)
    (ThreeCaps.at_most_three_factors _ (ok.outside_caps h))

end Layout
end ConvexOrthogonal.Oracle
