import ConvexOrthogonal.PlaneGraphs.Angular
import ConvexOrthogonal.Preliminaries.Reversal

/-!
# §4.2, Chains and Series Composition. Label `le:23`

This module treats the assignment problem for an arbitrary number of internal
vertices and arbitrary bend words on the edges. It uses no geometric existence
assumption. The outside walk of a path visits each pole once, in a sector of
four right angles. The two sectors at each internal vertex are checked
independently of the word traversals.
-/
namespace ConvexOrthogonal.Chain

/-- A chain has a last edge, preceded by zero or more edge-vertex pairs.
Each edge carries its bend word as read on L. Each vertex has two sector
entries, the first on L and the second on R. -/
inductive Assignment where
  | last (bends : Word)
  | step (bends : Word) (x y : Option Letter) (rest : Assignment)
  deriving Repr

namespace Assignment

/-- Number of internal vertices. -/
def vertices : Assignment → Nat
  | .last _ => 0
  | .step _ _ _ a => a.vertices + 1

/-- Each bend contributes one unit of cost and a vertex turn costs nothing. -/
def cost : Assignment → Nat
  | .last u => u.length
  | .step u _ _ a => u.length + a.cost

def Valid : Assignment → Prop
  | .last _ => True
  | .step _ x y a => sectorSize x + sectorSize y = 4 ∧ a.Valid

def left : Assignment → Word
  | .last u => u
  | .step u x _ a => u ++ x.toList ++ a.left

/-- Reverse traversal, using the other sector at each vertex. -/
def right : Assignment → Word
  | .last u => bar u
  | .step u _ y a => a.right ++ y.toList ++ bar u

theorem sector_iff (x y : Option Letter) :
    sectorSize x + sectorSize y = 4 ↔ y = x.map Letter.flip := by
  match x, y with
  | none, none | none, some .T | none, some .F
  | some .T, none | some .T, some .T | some .T, some .F
  | some .F, none | some .F, some .T | some .F, some .F => decide

/-- The right boundary is determined by the left one, including flat sectors. -/
theorem right_eq {a : Assignment} (h : a.Valid) : a.right = bar a.left := by
  induction a with
  | last _ => rfl
  | step u x y a ih =>
    obtain ⟨eq, ha⟩ := h
    rw [right, ih ha, (sector_iff _ _).mp eq, left]
    cases x <;> simp [bar, List.append_assoc]

/-- Two degree-one poles each contribute 2−4 to the outer walk. -/
theorem outer_rotation {a : Assignment} (h : a.Valid) :
    rot a.left + (2 - 4) + rot a.right + (2 - 4) = -4 := by
  rw [right_eq h, rot_bar]
  omega

/-- At most one letter can be free at each internal vertex. -/
theorem lower_bound (a : Assignment) : a.left.length - a.vertices ≤ a.cost := by
  induction a with
  | last _ => simp [left, cost, vertices]
  | step u x y a ih =>
    cases x <;> simp [left, cost, vertices] <;> omega

/-- Greedy allocation in the proof of Lemma 4.7. Empty edge bend lists
precede the last edge. Any unused degree-two vertices have two flat sectors. -/
def allocate : Nat → Word → Assignment
  | 0, w => .last w
  | n+1, [] => .step [] none none (allocate n [])
  | n+1, x::w => .step [] (some x) (some x.flip) (allocate n w)

theorem allocate_spec (n : Nat) (w : Word) :
    (allocate n w).vertices = n ∧ (allocate n w).Valid ∧
    (allocate n w).left = w ∧ (allocate n w).cost = w.length - n := by
  induction n generalizing w with
  | zero => simp [allocate, vertices, Valid, left, cost]
  | succ n ih =>
    cases w with
    | nil =>
      obtain ⟨hv, ha, hl, hc⟩ := ih []
      simp [allocate, vertices, hv, Valid, sector_iff, ha, left, hl, cost, hc]
    | cons x w =>
      obtain ⟨hv, ha, hl, hc⟩ := ih w
      simp [allocate, vertices, hv, Valid, sector_iff, ha, left, hl, cost, hc]

end Assignment

/-- `le:23`, fixed-word optimum. Natural subtraction is truncated at zero.
The upper bound is constructive. No bound on n or on the word is assumed. -/
theorem le_23_cost (n : Nat) (w : Word) :
    (∃ a : Assignment, a.vertices = n ∧ a.Valid ∧ a.left = w ∧
      a.right = bar w ∧ a.cost = w.length - n ∧
      rot a.left + (2 - 4) + rot a.right + (2 - 4) = -4) ∧
    (∀ a : Assignment, a.vertices = n → a.Valid → a.left = w →
      a.right = bar w ∧ w.length - n ≤ a.cost) := by
  obtain ⟨hv, ha, hl, hc⟩ := Assignment.allocate_spec n w
  constructor
  · exact ⟨Assignment.allocate n w, hv, ha, hl,
      by rw [Assignment.right_eq ha, hl], hc, Assignment.outer_rotation ha⟩
  · intro a hnum h hword
    rw [← hnum, ← hword]
    exact ⟨Assignment.right_eq h, a.lower_bound⟩

end ConvexOrthogonal.Chain
