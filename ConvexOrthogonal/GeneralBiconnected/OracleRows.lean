import ConvexOrthogonal.GeneralBiconnected.Choice
import ConvexOrthogonal.GeneralBiconnected.Restoration
import ConvexOrthogonal.SeriesParallel.SeriesTable

/-! §5.3, sec:oracle-represent and sec:oracle-rows. The same key
in two rows specifies the same frozen child. Non-frozen gadgets
contribute their individual sectors, as do the corners between children.
The number of reserved slots is independent of the requested state. -/
namespace ConvexOrthogonal.Oracle
open Common Restoration Compatibility Join
variable {E D K : Type}

inductive Bank where
  | left
  | right
  deriving DecidableEq

def kind (k : PairType) : Bank → PathType
  | .left => k.left
  | .right => k.right

def side (i : Item E) : Bank → Word
  | .left => i.2.L
  | .right => i.2.R

def label {u v : PoleSpec (Dart E)} (s : State u v) : Bank → Summary
  | .left => s.L
  | .right => s.R

/-- An unfrozen sector or the entire side of a frozen child. -/
abbrev Atom (D K : Type) := Sum D (K × Bank)
abbrev Words (K : Type) := K → Bank → Word
abbrev Row (D K : Type) := Rule × List (Atom D K)

def rowType : Rule → PathType
  | .cycle t | .path t _ => t
  | .inactive => .I

def block (W : Words K) : Atom D K → List (Slot D)
  | .inl d => [.inl d]
  | .inr (k,b) => (reserve (W k b)).map Sum.inr

def compile (W : Words K) (a : Row D K) : Rule × List (Slot D) :=
  (a.1,a.2.flatMap (block W))

def fragment (r : D → Option Letter) (W : Words K) : Atom D K → Word
  | .inl d => (r d).toList
  | .inr (k,b) => W k b

def line (r : D → Option Letter) (W : Words K) (a : Row D K) : Word :=
  (a.2.map (fragment r W)).flatten

def Aligned (roles : K → PairType) (a : Row D K) :=
  ∀ k b, Sum.inr (k,b) ∈ a.2 → kind (roles k) b = rowType a.1

def ImprovesAll (roles : K → PairType) (V W : Words K) :=
  ∀ k b, Improves (kind (roles k) b) (V k b) (W k b)

variable {a : Row D K} {W V : Words K} {roles : K → PairType}

private theorem block_eq (r : D → Option Letter) (W : Words K) (x : Atom D K) :
    strip ((block W x).map (Common.read r)) = fragment r W x := by
  rcases x with d | ⟨k,b⟩
  · cases h : r d <;> simp [block,strip,fragment,Common.read,h]
  · change strip (((reserve (W k b)).map Sum.inr).map (Common.read r)) = W k b
    rw [List.map_map]
    change strip ((reserve (W k b)).map id) = W k b
    rw [List.map_id,strip_reserve]

theorem read_compile (r : D → Option Letter) (W : Words K) (a : Row D K) :
    strip ((compile W a).2.map (Common.read r)) = line r W a := by
  obtain ⟨c,xs⟩ := a
  change strip ((xs.flatMap (block W)).map (Common.read r)) = (xs.map (fragment r W)).flatten
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.map_cons,List.flatten_cons,← ih,← block_eq]
    exact List.filterMap_append

theorem mem_compile (W : Words K) (a : Row D K) (d : D) :
    Sum.inl d ∈ (compile W a).2 ↔ Sum.inl d ∈ a.2 := by
  rw [compile,List.mem_flatMap]
  constructor
  · rintro ⟨i|⟨k,b⟩,hi,hm⟩
    · obtain rfl : d = i := by simpa [block] using hm
      exact hi
    · simp [block] at hm
  · exact fun h => ⟨.inl d,h,List.mem_cons_self⟩

theorem compile_length (hw : ∀ k b, (W k b).length ≤ 9) (a : Row D K) :
    (compile W a).2.length =
      (a.2.map (fun x => Sum.elim (fun _ => 1) (fun _ => 9) x)).sum := by
  obtain ⟨c,xs⟩ := a
  simp only [compile]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    rcases x with d | ⟨k,b⟩
    · rfl
    · have := hw k b
      simp only [block,List.length_map,reserve,List.length_append,List.length_replicate,Sum.elim_inr]
      omega

theorem compile_valid (W : Words K) (h : a.1.Valid a.2.length) :
    (compile W a).1.Valid (compile W a).2.length := by
  obtain ⟨c,xs⟩ := a
  cases c with
  | inactive | cycle => trivial
  | path t q =>
    have hv : 0 < xs.length ∧ Realizable t q := h
    refine ⟨List.length_pos_iff.mpr ?_,hv.2⟩
    cases xs with
    | nil => exact False.elim (Nat.lt_irrefl _ hv.1)
    | cons x xs =>
      rcases x with d | ⟨k,b⟩
      · simp [compile,block]
      · have : reserve (W k b) ≠ [] := by
          intro e
          have := congrArg List.length e
          simp only [reserve,List.length_append,List.length_map,List.length_replicate,List.length_nil] at this
          omega
        simp [compile,block,this]

theorem replace_line (r : D → Option Letter) (h : Aligned roles a)
    (im : ImprovesAll roles V W) :
    Replaces (rowType a.1) (a.2.map (fragment r V)) (a.2.map (fragment r W)) := by
  obtain ⟨c,xs⟩ := a
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have tail := ih (fun k b hm => h k b (List.mem_cons_of_mem _ hm))
    rcases x with d | ⟨k,b⟩
    · exact tail.corner (r d)
    · have ok := im k b
      rw [h k b List.mem_cons_self] at ok
      exact .cons ok tail

theorem preserve (r : D → Option Letter) (h : Aligned roles a)
    (im : ImprovesAll roles V W) (ok : a.1.accepts (line r W a)) :
    a.1.accepts (line r V a) := by
  have rep := replace_line r h im
  obtain ⟨c,xs⟩ := a
  cases c with
  | cycle t => exact (rep.face ok).1
  | path t q =>
    have test : Admissible t _ ∧ Dominates t (summary _) q := ok
    have swapped := (rep.path test.1).1
    exact ⟨swapped.1,swapped.2.2.trans test.2⟩
  | inactive =>
    have e : (xs.map (fragment r W)).flatten = [] := ok
    have imp := rep.linear (by change NoPair _ (xs.map (fragment r W)).flatten; rw [e]; rfl)
    rw [e] at imp
    exact imp.2.of_old_empty rfl

theorem bounded_request {t : PathType} {q : Summary} {w : Word}
    (h : (Rule.path t q).accepts w)
    (request : t = .O → ∃ z, Admissible .O z ∧ summary z = q ∧ caps z ≤ 3) :
    Chain.Bounded 3 t w ∧ Dominates t (summary w) q := by
  obtain ⟨hw,hd⟩ := h
  refine ⟨⟨hw,?_⟩,hd⟩
  rintro rfl
  obtain ⟨z,hz,rfl,le⟩ := request rfl
  exact Nat.le_trans (caps_mono hw.1 hz.1 hd) le

end ConvexOrthogonal.Oracle
