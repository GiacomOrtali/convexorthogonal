import ConvexOrthogonal.GeneralBiconnected.PathArcs
import ConvexOrthogonal.SeriesParallel.Joins
import ConvexOrthogonal.GeneralBiconnected.Frozen

/-! §5.4. Row constraints on a fixed set of corners.
An inactive lens face has zero demand. The retained corners are flat.
An active cycle has the same radial capacities as a cut cycle. -/
namespace ConvexOrthogonal.Common
open PathArcs
inductive Rule where
  | cycle (t : PathType)
  | path (t : PathType) (q : Summary)
  | inactive

def Rule.Valid (c : Rule) (n : Nat) : Prop :=
  match c with
  | .path t q => 0 < n ∧ Realizable t q
  | _ => True

def Rule.accepts (c : Rule) (w : Word) : Prop :=
  match c with
  | .cycle t => Join.Closed t w
  | .path t q => Admissible t w ∧ Dominates t (summary w) q
  | .inactive => w = []

/-- This predicate sees only the net rotation inflows, before any
word is formed. A mask forces every input to be zero. -/
def Rule.arcs (c : Rule) (ρ : List Int) : Prop :=
  match c with
  | .cycle t => ∃ a, Row t 2 ρ a a 4
  | .path t q =>
    if q.first = none then (∀ a ∈ ρ, a = 0) ∧ Row t 2 ρ 0 0 0
    else Row t 2 ρ (PathFlow.initial t q) (PathFlow.terminal t q)
      (t.signed q.r + PathFlow.initial t q - PathFlow.terminal t q)
  | .inactive => (∀ a ∈ ρ, a = 0) ∧ Row .I 2 ρ 0 0 0

theorem Rule.correct {c : Rule} {xs : Entries} (h : c.Valid xs.length) :
    c.arcs (xs.map entryRot) ↔ c.accepts (strip xs) := by
  cases c with
  | cycle t =>
    simp only [arcs, row_iff_trace, accepts, Join.Closed]
    exact cycle_collector_iff t xs (by decide)
  | path t q =>
    have hv : 0 < xs.length ∧ Realizable t q := h
    rw [accepts, ← network_iff (List.ne_nil_of_length_pos hv.1) hv.2]
    simp [arcs, Network]
  | inactive =>
    simp only [arcs, row_iff_trace, accepts]
    rw [← PathFlow.masked_iff .I]
    simp [PathFlow.Masked]

/-- Empty slots may occur anywhere, even before the first or after
the last active corner. The memory and radial flows may be chosen anew. -/
theorem Rule.padding {c : Rule} {xs ys : Entries} (hx : c.Valid xs.length)
    (hy : c.Valid ys.length) (h : strip xs = strip ys) :
    c.arcs (xs.map entryRot) ↔ c.arcs (ys.map entryRot) := by
  rw [correct hx,correct hy,h]

theorem cycle_common (t : PathType) {xs ys : Entries} (h : strip xs = strip ys) :
    (Rule.cycle t).arcs (ys.map entryRot) ↔ FaceArcs.Cycle t (xs.map entryRot) := by
  rw [Rule.correct (by trivial : (Rule.cycle t).Valid ys.length),FaceArcs.cycle_iff, h]
  rfl

/-- Populate exactly nine slots in traversal order. -/
def reserve (w : Word) : Entries := w.map some ++ List.replicate (9-w.length) none

theorem strip_reserve (w : Word) : strip (reserve w) = w := by
  have empty (n : Nat) : strip (List.replicate n none) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  have full : strip (w.map some) = w := by
    induction w with
    | nil => rfl
    | cons x w ih => exact congrArg (List.cons x) ih
  unfold reserve strip
  rw [List.filterMap_append, show (w.map some).filterMap id = w from full,
    show (List.replicate _ (none : Option Letter)).filterMap id = [] from empty _, List.append_nil]

theorem reserve_length {w : Word} {t : PathType} {q : Summary} (h : Frozen.Shortest t q w) :
    (reserve w).length = 9 := by
  have ht := h.2.2.1
  have le : Frozen.slots t ≤ 9 := by cases t <;> decide
  simp only [reserve, List.length_append, List.length_map, List.length_replicate]
  omega

theorem strip_all (ws : List Word) : strip (ws.flatMap reserve) = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.flatten_cons]
    unfold strip
    rw [List.filterMap_append, show (reserve w).filterMap id = w from strip_reserve w,
      show (ws.flatMap reserve).filterMap id = ws.flatten from ih]

end ConvexOrthogonal.Common
