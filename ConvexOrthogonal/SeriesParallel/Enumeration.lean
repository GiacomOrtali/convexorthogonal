import ConvexOrthogonal.GeneralBiconnected.Frozen
import ConvexOrthogonal.SeriesParallel.StateCount

/-! §4.1 de:state, le:20. A graph-independent enumeration procedure.
We use all words of length at most nine to enumerate individual summaries,
never whole representations. Completeness follows from shortening and the
balance bounds, not a bounded instance search. -/
namespace ConvexOrthogonal.Enumeration
variable {D : Type}

/-- Lists of a specified length over a finite alphabet. -/
def strings (xs : List D) : Nat → List (List D)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (strings xs n).map (x :: ·)

theorem mem_strings {xs ys : List D} {n : Nat} :
    ys ∈ strings xs n ↔ ys.length = n ∧ ys ⊆ xs := by
  induction n generalizing ys with
  | zero => cases ys <;> simp [strings]
  | succ n ih =>
    cases ys with
    | nil => simp [strings]
    | cons y ys =>
      simp only [strings,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.cons_subset]
      constructor
      · rintro ⟨x,hx,z,hz,rfl,rfl⟩
        exact ⟨(ih.mp hz).1,hx,(ih.mp hz).2⟩
      · rintro ⟨e,hm,sub⟩
        exact ⟨y,hm,ys,ih.mpr ⟨e,sub⟩,rfl,rfl⟩

theorem strings_count (xs : List D) (n : Nat) : (strings xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    have h (ys : List D) :
        (ys.flatMap fun x => (strings xs n).map (x :: ·)).length = xs.length ^ n * ys.length := by
      induction ys with
      | nil => simp
      | cons x ys ht =>
        rw [List.flatMap_cons,List.length_append, List.length_map,ih,ht,
          List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [strings,h,Nat.pow_succ]

section
variable [DecidableEq D] (u : PoleSpec D)

def makePort (a b : List D) (s : List Nat) : Option (PortRecord u) :=
  if h : a.Perm u.inside ∧ b.Perm u.outside ∧ s.length = (a ++ b).length ∧
      (∀ x ∈ s, 0 < x) ∧ s.sum = 4 then
    some ⟨a,b,s,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

def ports : List (PortRecord u) :=
  let n := u.inside.length + u.outside.length
  if n ≤ 4 then
    (strings u.inside u.inside.length).flatMap fun a =>
      (strings u.outside u.outside.length).flatMap fun b =>
        (strings [1,2,3,4] n).filterMap (makePort u a b)
  else []

private theorem term_le {xs : List Nat} {n : Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  rw [List.sum_append,List.sum_cons]
  omega

theorem mem_ports (p : PortRecord u) : p ∈ ports u := by
  have n := p.degree_le_four
  unfold PortRecord.order at n
  have len := p.sizes
  rw [List.length_append,p.block_perm.length_eq,p.rest_perm.length_eq] at n len
  unfold ports
  simp only [ite_eq_left n]
  refine List.mem_flatMap.mpr ⟨p.block,mem_strings.mpr
      ⟨p.block_perm.length_eq,fun _ => p.block_perm.mem_iff.mp⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨p.rest,mem_strings.mpr
      ⟨p.rest_perm.length_eq,fun _ => p.rest_perm.mem_iff.mp⟩,?_⟩
  refine List.mem_filterMap.mpr ⟨p.sectors,mem_strings.mpr ⟨len,?_⟩,?_⟩
  · intro x hx
    have := term_le hx
    have := p.positive x hx
    have := p.total
    simp
    omega
  · unfold makePort
    split
    · rfl
    · next no => exact (no ⟨p.block_perm,p.rest_perm,p.sizes,p.positive,p.total⟩).elim
end

abbrev Real (t : PathType) := {q : Summary // Realizable t q}

def toSummary (t : PathType) (w : Word) : Option (Real t) :=
  if h : Chain.Bounded 4 t w then
    some ⟨summary w,w,(Chain.bounded_four _ _).mp h,rfl⟩
  else none

def summaries (t : PathType) : List (Real t) :=
  ((Chain.words 9).filterMap (toSummary t)).eraseDups

theorem mem_summaries {t : PathType} (q : Real t) (h : q.val.r ≤ 5) : q ∈ summaries t := by
  have short : ∃ w, Admissible t w ∧ summary w = q.val ∧ w.length ≤ 9 := by
    obtain ⟨w,hw,eq⟩ := q.property
    rw [← eq] at h ⊢
    cases t with
    | I => exact Frozen.shorten_inner w hw.1 h
    | O =>
      obtain ⟨v,hv,hs,hc,_,le⟩ := shorten_outer w hw.1
      have := hw.2 rfl
      exact ⟨v,⟨hv,fun _ => by omega⟩,hs,by omega⟩
  obtain ⟨w,hw,hs,le⟩ := short
  unfold summaries
  rw [List.mem_eraseDups]
  refine List.mem_filterMap.mpr ⟨w,(Chain.mem_words 9 w).mpr le,?_⟩
  unfold toSummary
  split
  · exact congrArg some (Subtype.ext hs)
  · exact absurd ((Chain.bounded_four _ _).mpr hw) (by assumption)

variable {u v : PoleSpec D}

def makeState (a : PortRecord u) (b : PortRecord v) (k : PairType)
    (x : Real k.left) (y : Real k.right) : Option (State u v) :=
  if h : x.val.r + y.val.r + (2 - (a.alpha : Int)) + (2 - (b.alpha : Int)) = -4 then
    some ⟨a,b,k,x.val,y.val,x.property,y.property,h⟩
  else none

variable [DecidableEq D]

def states (u v : PoleSpec D) : List (State u v) :=
  (ports u).flatMap fun a => (ports v).flatMap fun b =>
    [PairType.II,.IO,.OI].flatMap fun k =>
      (summaries k.left).flatMap fun x =>
        (summaries k.right).filterMap (makeState a b k x)

theorem mem_states (s : State u v) : s ∈ states u v := by
  have hk : s.kind ∈ [PairType.II,.IO,.OI] := by cases s.kind <;> simp
  refine List.mem_flatMap.mpr ⟨s.portU,mem_ports _ _, List.mem_flatMap.mpr ⟨s.portV,
    mem_ports _ _,List.mem_flatMap.mpr ⟨s.kind,hk, List.mem_flatMap.mpr
      ⟨⟨s.L,s.realL⟩,mem_summaries _ s.rotation_bounds.1.2, List.mem_filterMap.mpr
        ⟨⟨s.R,s.realR⟩,mem_summaries _ s.rotation_bounds.2.2,?_⟩⟩⟩⟩⟩
  unfold makeState
  split
  · rfl
  · exact absurd s.balance (by assumption)

end ConvexOrthogonal.Enumeration
