import ConvexOrthogonal.GeneralBiconnected.OracleSplit
import ConvexOrthogonal.GeneralBiconnected.OracleExtract
import ConvexOrthogonal.GeneralBiconnected.MessageBounds

/-! §5.3. Determine the non-chain children to freeze before choosing
their gadget types. A physical boundary walk and the sides of each
real branch suffice. Each capped side contributes at least one cap to
the sole exterior walk. Sectors between sides can add further caps. -/
namespace ConvexOrthogonal.Oracle
open Seam
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

structure Exposure (J E : Type) where
  paths : Routes J
  route : J × Bank → Side E

namespace Exposure

variable (R : Exposure J E)

def walk (xs : List (J × Bank)) := xs.flatMap fun x => (R.route x).darts

def Shows (i : Item E) :=
  R.walk (R.paths.l :: R.paths.ls) = i.2.left.darts ∧
  R.walk (R.paths.r :: R.paths.rs) = i.2.right.darts

def outside : PairType → List (J × Bank)
  | .II => []
  | .IO => R.paths.r :: R.paths.rs
  | .OI => R.paths.l :: R.paths.ls

def carriers (i : Item E) :=
  ((R.outside i.2.kind).filter (fun x => 0 < caps ((R.route x).word i.2.shape))).map Prod.fst

private theorem count (s : Shape E) (xs : List (J × Bank)) :
    (xs.filter (fun x => 0 < caps ((R.route x).word s))).length ≤
      caps (s.pathWord (R.walk xs)) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have step : s.pathWord (R.walk (x :: xs)) =
        (R.route x).word s ++ s.boundary (R.walk xs) := by
      change s.pathWord ((R.route x).start :: ((R.route x).rest ++ R.walk xs)) = _
      rw [Shape.pathWord,Shape.boundary_append,Side.word,List.append_assoc]
    have le := caps_infix_le (s.path_infix (R.walk xs) (R.walk xs) (List.infix_refl _))
    rw [step,List.filter_cons]
    unfold caps at *
    rw [pairs_append]
    simp only [decide_eq_true_eq]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem three (showing : R.Shows i) (small : Small i) :
    (R.carriers i).length ≤ 3 := by
  rw [carriers,List.length_map]
  apply Nat.le_trans (R.count _ _)
  cases eq : i.2.kind
  · exact Nat.zero_le _
  · rw [outside,showing.2]
    exact small.2 (by rw [eq]; rfl)
  · rw [outside,showing.1]
    exact small.1 (by rw [eq]; rfl)

theorem carrier_iff (i : Item E) (j : J) :
    j ∈ R.carriers i ↔ ∃ b, (j,b) ∈ R.outside i.2.kind ∧
      0 < caps ((R.route (j,b)).word i.2.shape) := by
  simp only [carriers,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,b⟩,⟨h,lt⟩,e⟩
    change k = j at e
    subst k
    exact ⟨b,h,lt⟩
  · rintro ⟨b,h,lt⟩
    exact ⟨(j,b),⟨h,lt⟩,rfl⟩

variable [DecidableEq J]

def additional (i : Item E) (eligible : Finset J) := (R.carriers i).toFinset ∩ eligible

theorem tested (showing : R.Shows i) (small : Small i) (eligible : Finset J) :
    R.additional i eligible ∈ MessageBounds.choices eligible := by
  rw [MessageBounds.choices,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨Finset.inter_subset_right,le_trans (Finset.card_le_card Finset.inter_subset_left)
    (le_trans (List.toFinset_card_le _) (R.three showing small))⟩

end Exposure

namespace Wiring
variable {P : Pieces B A}

def view (W : Wiring B A) (P : Pieces B A) : Exposure J E := ⟨W.paths,Pieces.route P⟩

theorem Split.shows (h : W.Split P i) : (W.view P).Shows i := ⟨h.left,h.right⟩

theorem Tagged.outer_all (h : W.Tagged q) (all : ∀ j, j ∈ B.keys) (ports : Ports q i)
    (P : Pieces B A) (x : J × Bank) :
    x ∈ (W.view P).outside i.2.kind ↔ kind ((B.model x.1).role A) x.2 = .O := by
  rw [ports.1]
  constructor
  · intro hm
    cases e : q.kind <;> simp only [Exposure.outside,view,e] at hm
    · contradiction
    · rw [h.right x hm,e]; rfl
    · rw [h.left x hm,e]; rfl
  · intro out
    have hm : x ∈ (W.paths.outer :: W.inner).flatten := by
      apply W.onWalks.mem_iff.mpr
      exact List.mem_flatMap.mpr ⟨x.1,all _,by rcases x with ⟨_,_|_⟩ <;> simp⟩
    rw [List.flatten_cons,Routes.outer] at hm
    rcases List.mem_append.mp hm with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · have ht := (h.right x hx).symm.trans out
        cases e : q.kind <;> simp [e,PairType.right] at ht
        exact hx
      · have ht := (h.left x hx).symm.trans out
        cases e : q.kind <;> simp [e,PairType.left] at ht
        exact hx
    · obtain ⟨xs,hs,hx⟩ := List.mem_flatten.mp hx
      rw [h.inner _ hs _ hx] at out
      contradiction

theorem Tagged.outer (h : W.Tagged q) (idx : B.Indexed A q) (ports : Ports q i)
    (P : Pieces B A) (x : J × Bank) :
    x ∈ (W.view P).outside i.2.kind ↔ kind ((B.model x.1).role A) x.2 = .O :=
  h.outer_all idx.all ports P x

/-- Conditions on the chosen set of additional frozen components.
A non-chain component assigned a lens on an exterior path was eligible
and has not been selected for freezing. -/
def Unfrozen (B : Bundle J D K E) (A : Layout D K E) (eligible chosen : Finset J) :=
  ∀ j x, B.model j = .lens x → (B.model j).role A ≠ .II → j ∈ eligible ∧ j ∉ chosen

variable [DecidableEq J] [DecidableEq E] {pin : D → Option Int}

omit [DecidableEq E] in
theorem Tagged.free (tags : W.Tagged q) (all : ∀ j, j ∈ B.keys) (ports : Ports q i)
    {eligible : Finset J} (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    {j x} (lens : B.model j = .lens x) {G : Plane E} (p : PartialShape G)
    (role : p.kind = (B.model j).role A)
    (left : p.L = (P j).branch.left.word i.2.shape)
    (right : p.R = (P j).branch.right.word i.2.shape) : Lens.CapFree p := by
  have zero (b) (out : kind ((B.model j).role A) b = .O) :
      caps (((W.view P).route (j,b)).word i.2.shape) = 0 := by
    have diff : (B.model j).role A ≠ .II := by
      intro e
      rw [e] at out
      cases b <;> contradiction
    obtain ⟨yes,no⟩ := unfrozen j x lens diff
    apply Nat.eq_zero_of_not_pos
    intro lt
    exact no (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
      (((W.view P).carrier_iff i j).mpr ⟨b,(tags.outer_all all ports P _).mpr out,lt⟩),yes⟩)
  rw [Lens.CapFree,role,left,right]
  exact ⟨zero .left,zero .right⟩

theorem Split.cutOf (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (marks : Marks P i) (small : Small i)
    (rows : A.Indexed q) (full : W.Complete q pin) {eligible : Finset J}
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    (compatible : ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (Pieces.join P i x)) :
    A.CutOf i := by
  obtain ⟨S,T,rd,join,words⟩ := split.readout ports tags idx marks small
  refine rd.cutOf idx rows full ?_ (by rw [join]; exact compatible)
  intro j x lens
  exact tags.free idx.all ports unfrozen lens _ (words j).1 (words j).2.1 (words j).2.2

end Wiring
end ConvexOrthogonal.Oracle
