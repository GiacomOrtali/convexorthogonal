import Mathlib

/-!
# Convex orthogonal drawings: cyclic rotation invariant

Step 1: combinatorial cyclic rotation invariant.

Step 2a: discrete orthogonal polygons and executable examples.

true = convex 90-degree corner (rotation +1)
false = reflex 270-degree corner (rotation -1)

Straight angles have already been removed.

The list is cyclic: the final corner is adjacent
to the first one.

No geometric equivalence theorem is asserted here.
-/

namespace ConvexOrthogonal

/-!
## Step 1: Combinatorial cyclic rotation invariant
-/

/-- The signed rotation of a non-straight corner. -/
def turn : Bool → ℤ
  | true  => 1
  | false => -1

/-- The contribution of two consecutive corners. -/
def pairScore : Bool → Bool → ℤ
  | true,  true  => 1
  | false, false => -1
  | _,     _     => 0

/-- Indicator for two convex corners. -/
def pairCC (a b : Bool) : ℤ :=
  if a && b then 1 else 0

/-- Indicator for two reflex corners. -/
def pairRR (a b : Bool) : ℤ :=
  if (!a) && (!b) then 1 else 0

/-- Sum of pair weights along a path. -/
def pathWeight (w : Bool → Bool → ℤ) (a : Bool)
    (rest : List Bool) (last : Bool) : ℤ :=
  match rest with
  | [] => w a last
  | b :: bs => w a b + pathWeight w b bs last

/-- Sum of pair weights around a cyclic list. -/
def cycleWeight (w : Bool → Bool → ℤ)
    (xs : List Bool) : ℤ :=
  match xs with
  | [] => 0
  | a :: rest => pathWeight w a rest a

/-- Total signed rotation. -/
def turnSum (xs : List Bool) : ℤ :=
  (xs.map turn).sum

private theorem pairScore_double (a b : Bool) :
    2 * pairScore a b = turn a + turn b := by
  cases a <;> cases b <;> decide

private theorem pairScore_eq_diff (a b : Bool) :
    pairScore a b = pairCC a b - pairRR a b := by
  cases a <;> cases b <;> decide

private theorem pathWeight_score_double
    (a last : Bool) (rest : List Bool) :
    2 * pathWeight pairScore a rest last =
      turn a + 2 * turnSum rest + turn last := by
  induction rest generalizing a with
  | nil =>
      change 2 * pairScore a last =
        turn a + 2 * 0 + turn last
      simpa using pairScore_double a last
  | cons b bs ih =>
      change
        2 * (pairScore a b +
          pathWeight pairScore b bs last) =
        turn a + 2 * (turn b + turnSum bs) +
          turn last
      rw [mul_add, pairScore_double a b, ih b]
      ring

private theorem pathWeight_score_eq_diff
    (a last : Bool) (rest : List Bool) :
    pathWeight pairScore a rest last =
      pathWeight pairCC a rest last -
        pathWeight pairRR a rest last := by
  induction rest generalizing a with
  | nil =>
      change pairScore a last =
        pairCC a last - pairRR a last
      exact pairScore_eq_diff a last
  | cons b bs ih =>
      change
        pairScore a b +
          pathWeight pairScore b bs last =
        (pairCC a b +
          pathWeight pairCC b bs last) -
        (pairRR a b +
          pathWeight pairRR b bs last)
      rw [pairScore_eq_diff a b, ih b]
      ring

private theorem cycleWeight_score_eq_turnSum
    (xs : List Bool) :
    cycleWeight pairScore xs = turnSum xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      have h :=
        pathWeight_score_double a a rest
      change
        2 * pathWeight pairScore a rest a =
          turn a + 2 * turnSum rest + turn a at h
      change
        pathWeight pairScore a rest a =
          turn a + turnSum rest
      omega

private theorem cycleWeight_score_eq_diff
    (xs : List Bool) :
    cycleWeight pairScore xs =
      cycleWeight pairCC xs -
        cycleWeight pairRR xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      change
        pathWeight pairScore a rest a =
          pathWeight pairCC a rest a -
            pathWeight pairRR a rest a
      exact pathWeight_score_eq_diff a a rest

/-!
Main counting identity:

For every cyclic Boolean word,

    #CC - #RR = total rotation.
-/

theorem convexPairs_sub_reflexPairs
    (xs : List Bool) :
    cycleWeight pairCC xs -
      cycleWeight pairRR xs = turnSum xs := by
  calc
    cycleWeight pairCC xs -
        cycleWeight pairRR xs =
          cycleWeight pairScore xs :=
            (cycleWeight_score_eq_diff xs).symm
    _ = turnSum xs :=
      cycleWeight_score_eq_turnSum xs

/-- No reflex-reflex pair along a path. -/
def noRRPath (a : Bool)
    (rest : List Bool) (last : Bool) : Prop :=
  match rest with
  | [] => (a || last) = true
  | b :: bs =>
      (a || b) = true ∧ noRRPath b bs last

/-- No cyclically consecutive reflex corners. -/
def noConsecutiveReflex : List Bool → Prop
  | [] => True
  | a :: rest => noRRPath a rest a

private theorem pairRR_zero_iff (a b : Bool) :
    pairRR a b = 0 ↔ (a || b) = true := by
  cases a <;> cases b <;> decide

private theorem pairRR_nonneg (a b : Bool) :
    0 ≤ pairRR a b := by
  cases a <;> cases b <;> decide

private theorem pathRR_nonneg (last : Bool) :
    ∀ (rest : List Bool) (a : Bool),
      0 ≤ pathWeight pairRR a rest last := by
  intro rest
  induction rest with
  | nil =>
      intro a
      change 0 ≤ pairRR a last
      exact pairRR_nonneg a last
  | cons b bs ih =>
      intro a
      change
        0 ≤ pairRR a b +
          pathWeight pairRR b bs last
      exact add_nonneg
        (pairRR_nonneg a b) (ih b)

private theorem noRRPath_weight_zero (last : Bool) :
    ∀ (rest : List Bool) (a : Bool),
      noRRPath a rest last →
        pathWeight pairRR a rest last = 0 := by
  intro rest
  induction rest with
  | nil =>
      intro a h
      change (a || last) = true at h
      change pairRR a last = 0
      exact (pairRR_zero_iff a last).2 h
  | cons b bs ih =>
      intro a h
      change
        (a || b) = true ∧
          noRRPath b bs last at h
      change
        pairRR a b +
          pathWeight pairRR b bs last = 0
      rw [
        (pairRR_zero_iff a b).2 h.1,
        ih b h.2
      ]
      ring

private theorem weight_zero_noRRPath (last : Bool) :
    ∀ (rest : List Bool) (a : Bool),
      pathWeight pairRR a rest last = 0 →
        noRRPath a rest last := by
  intro rest
  induction rest with
  | nil =>
      intro a h
      change pairRR a last = 0 at h
      change (a || last) = true
      exact (pairRR_zero_iff a last).1 h
  | cons b bs ih =>
      intro a h
      change
        pairRR a b +
          pathWeight pairRR b bs last = 0 at h
      have h₁ : pairRR a b = 0 := by
        have hnon₁ := pairRR_nonneg a b
        have hnon₂ := pathRR_nonneg last bs b
        omega
      have h₂ :
          pathWeight pairRR b bs last = 0 := by
        have hnon₁ := pairRR_nonneg a b
        have hnon₂ := pathRR_nonneg last bs b
        omega
      change
        (a || b) = true ∧
          noRRPath b bs last
      exact ⟨
        (pairRR_zero_iff a b).1 h₁,
        ih b h₂
      ⟩

/-!
The local prohibition is equivalent to having
zero reflex-reflex adjacent pairs.
-/

theorem noConsecutiveReflex_iff_noRR
    (xs : List Bool) :
    noConsecutiveReflex xs ↔
      cycleWeight pairRR xs = 0 := by
  cases xs with
  | nil =>
      simp [noConsecutiveReflex, cycleWeight]
  | cons a rest =>
      change
        noRRPath a rest a ↔
          pathWeight pairRR a rest a = 0
      exact ⟨
        noRRPath_weight_zero a rest a,
        weight_zero_noRRPath a rest a
      ⟩

/-!
MAIN THEOREM

Assume total rotation = 4.

Then:

    #CC = 4

if and only if

    no two cyclically adjacent
    non-straight corners are reflex.
-/

theorem four_convex_pairs_iff_no_consecutive_reflex
    (xs : List Bool)
    (hrot : turnSum xs = 4) :
    cycleWeight pairCC xs = 4 ↔
      noConsecutiveReflex xs := by
  have hidentity :=
    convexPairs_sub_reflexPairs xs
  constructor
  · intro hCC
    apply (noConsecutiveReflex_iff_noRR xs).2
    omega
  · intro hLocal
    have hRR :=
      (noConsecutiveReflex_iff_noRR xs).1 hLocal
    omega

/-!
Concrete sanity checks for Step 1.
-/

example :
    turnSum [true, true, true, true] = 4 := by
  decide

example :
    cycleWeight pairCC
      [true, true, true, true] = 4 := by
  decide

example :
    noConsecutiveReflex
      [true, true, true, true] := by
  simp [noConsecutiveReflex, noRRPath]

example :
    turnSum
      [true, true, false, false,
       true, true, true, true] = 4 := by
  decide

example :
    ¬ noConsecutiveReflex
      [true, true, false, false,
       true, true, true, true] := by
  simp [noConsecutiveReflex, noRRPath]

example :
    cycleWeight pairCC
      [true, true, false, false,
       true, true, true, true] = 5 := by
  decide

/-!
## Step 2a: Discrete orthogonal polygons
-/

abbrev Pt := ℤ × ℤ

/-- Cyclic indexing, with a harmless default for the empty list. -/
def pointAt (pts : List Pt) (i : Nat) : Pt :=
  (pts[i % pts.length]?).getD (0, 0)

/-- A nondegenerate horizontal edge. -/
def horizontalB (a b : Pt) : Bool :=
  decide (a.2 = b.2 ∧ a.1 ≠ b.1)

/-- A nondegenerate vertical edge. -/
def verticalB (a b : Pt) : Bool :=
  decide (a.1 = b.1 ∧ a.2 ≠ b.2)

/-- Every cyclic edge is axis-aligned and nondegenerate. -/
def isAxisEdges (pts : List Pt) : Bool :=
  (List.range pts.length).all fun i =>
    horizontalB (pointAt pts i) (pointAt pts (i + 1)) ||
    verticalB (pointAt pts i) (pointAt pts (i + 1))

/-- Every pair of consecutive cyclic edges has opposite orientations. -/
def isAlternating (pts : List Pt) : Bool :=
  (List.range pts.length).all fun i =>
    let a := pointAt pts i
    let b := pointAt pts (i + 1)
    let c := pointAt pts (i + 2)
    (horizontalB a b && verticalB b c) ||
    (verticalB a b && horizontalB b c)

/--
The permitted intersection for two edges indexed by i < j:
their common endpoint if they are adjacent, none otherwise.
-/
def sharedVertex (pts : List Pt) (i j : Nat) : Option Pt :=
  if j = i + 1 then
    some (pointAt pts j)
  else if i = 0 ∧ j + 1 = pts.length then
    some (pointAt pts 0)
  else
    none

/--
Two nondegenerate axis-aligned closed segments intersect only at
`shared` (when present), or are disjoint (when `shared = none`).

Collinear intersections are handled as intervals, including endpoints.
-/
def segmentPairOK
    (a b c d : Pt) (shared : Option Pt) : Bool :=

  if horizontalB a b && horizontalB c d then

    if decide (a.2 = c.2) then
      let lo := max (min a.1 b.1) (min c.1 d.1)
      let hi := min (max a.1 b.1) (max c.1 d.1)

      if decide (lo ≤ hi) then
        decide (lo = hi ∧ shared = some (lo, a.2))
      else
        true
    else
      true

  else if verticalB a b && verticalB c d then

    if decide (a.1 = c.1) then
      let lo := max (min a.2 b.2) (min c.2 d.2)
      let hi := min (max a.2 b.2) (max c.2 d.2)

      if decide (lo ≤ hi) then
        decide (lo = hi ∧ shared = some (a.1, lo))
      else
        true
    else
      true

  else if horizontalB a b && verticalB c d then

    if decide (
        min a.1 b.1 ≤ c.1 ∧
        c.1 ≤ max a.1 b.1 ∧
        min c.2 d.2 ≤ a.2 ∧
        a.2 ≤ max c.2 d.2
      ) then
      decide (shared = some (c.1, a.2))
    else
      true

  else if verticalB a b && horizontalB c d then

    if decide (
        min c.1 d.1 ≤ a.1 ∧
        a.1 ≤ max c.1 d.1 ∧
        min a.2 b.2 ≤ c.2 ∧
        c.2 ≤ max a.2 b.2
      ) then
      decide (shared = some (a.1, c.2))
    else
      true

  else
    false

/--
Simple cyclic boundary:

* Nonadjacent closed edges are disjoint.
* Adjacent edges intersect only at their designated common vertex.
-/
def isSimpleB (pts : List Pt) : Bool :=
  (List.range pts.length).all fun i =>
    (List.range pts.length).all fun j =>
      if i < j then
        segmentPairOK
          (pointAt pts i)
          (pointAt pts (i + 1))
          (pointAt pts j)
          (pointAt pts (j + 1))
          (sharedVertex pts i j)
      else
        true

/-- A nondegenerate, alternating, simple orthogonal polygon. -/
structure OrthoPoly where
  pts : List Pt
  length_ge_four : 4 ≤ pts.length
  axis_edges : isAxisEdges pts = true
  alternating : isAlternating pts = true
  simple : isSimpleB pts = true

/-!
## Corners and signed rotation
-/

/--
The turn at vertex i, computed using the determinant.

A positive determinant represents a left turn.
-/
def turnAt (P : OrthoPoly) (i : Nat) : Bool :=
  let prev := pointAt P.pts (i + P.pts.length - 1)
  let curr := pointAt P.pts i
  let next := pointAt P.pts (i + 1)

  decide (
    (curr.1 - prev.1) * (next.2 - curr.2) -
    (curr.2 - prev.2) * (next.1 - curr.1) > 0
  )

/-- Cyclic word of non-straight corners, starting at vertex zero. -/
def cornerWord (P : OrthoPoly) : List Bool :=
  (List.range P.pts.length).map (turnAt P)

/-- Step 1's signed rotation applied to the computed corners. -/
def polygonTurnSum (P : OrthoPoly) : ℤ :=
  turnSum (cornerWord P)

/-!
## Interior cells
-/

/--
Does a vertical edge cross the rightward ray through the centre
of cell (i,j)?

The integer comparisons encode the half-open y interval.
-/
def crossesCellRay
    (a b : Pt) (i j : ℤ) : Bool :=
  decide (
    a.1 = b.1 ∧
    a.2 ≠ b.2 ∧
    i < a.1 ∧
    min a.2 b.2 ≤ j ∧
    j < max a.2 b.2
  )

/--
Odd-even interior of the open unit cell
centred at (i+1/2,j+1/2).
-/
def insideB (P : OrthoPoly) (i j : ℤ) : Bool :=
  decide (
    ((List.range P.pts.length).filter fun k =>
      crossesCellRay
        (pointAt P.pts k)
        (pointAt P.pts (k + 1))
        i j
    ).length % 2 = 1
  )

/-!
## Discrete orthogonal convexity
-/

/-- Every horizontal row of interior cells is an interval. -/
def rowConvex (P : OrthoPoly) : Prop :=
  ∀ j a b k : ℤ,
    insideB P a j = true →
    insideB P b j = true →
    a ≤ k →
    k ≤ b →
    insideB P k j = true

/-- Every vertical column of interior cells is an interval. -/
def colConvex (P : OrthoPoly) : Prop :=
  ∀ i a b k : ℤ,
    insideB P i a = true →
    insideB P i b = true →
    a ≤ k →
    k ≤ b →
    insideB P i k = true

/--
Discrete orthogonal convexity.

No convexity condition is imposed on an external face.
-/
def OrthoConvex (P : OrthoPoly) : Prop :=
  rowConvex P ∧ colConvex P

/-!
## Bounding box and executable convexity test
-/

/-- Minimum vertex x-coordinate. -/
def minX (P : OrthoPoly) : ℤ :=
  P.pts.foldl
    (fun m p => min m p.1)
    (pointAt P.pts 0).1

/-- Maximum vertex x-coordinate. -/
def maxX (P : OrthoPoly) : ℤ :=
  P.pts.foldl
    (fun m p => max m p.1)
    (pointAt P.pts 0).1

/-- Minimum vertex y-coordinate. -/
def minY (P : OrthoPoly) : ℤ :=
  P.pts.foldl
    (fun m p => min m p.2)
    (pointAt P.pts 0).2

/-- Maximum vertex y-coordinate. -/
def maxY (P : OrthoPoly) : ℤ :=
  P.pts.foldl
    (fun m p => max m p.2)
    (pointAt P.pts 0).2

/-- Integer cell indices satisfying minX ≤ i < maxX. -/
def cellXs (P : OrthoPoly) : List ℤ :=
  (List.range
    (Int.toNat (maxX P - minX P))).map fun n =>
      minX P + (n : ℤ)

/-- Integer cell indices satisfying minY ≤ j < maxY. -/
def cellYs (P : OrthoPoly) : List ℤ :=
  (List.range
    (Int.toNat (maxY P - minY P))).map fun n =>
      minY P + (n : ℤ)

/--
Finite bounding-box test for row convexity.

Used only for executable examples.
-/
def rowConvexB (P : OrthoPoly) : Bool :=
  (cellYs P).all fun j =>
    (cellXs P).all fun a =>
      (cellXs P).all fun b =>
        (cellXs P).all fun k =>
          if insideB P a j &&
             insideB P b j &&
             decide (a ≤ k ∧ k ≤ b) then
            insideB P k j
          else
            true

/--
Finite bounding-box test for column convexity.

Used only for executable examples.
-/
def colConvexB (P : OrthoPoly) : Bool :=
  (cellXs P).all fun i =>
    (cellYs P).all fun a =>
      (cellYs P).all fun b =>
        (cellYs P).all fun k =>
          if insideB P i a &&
             insideB P i b &&
             decide (a ≤ k ∧ k ≤ b) then
            insideB P i k
          else
            true

/--
Executable finite test.

Not yet proved equivalent to OrthoConvex.
-/
def orthoConvexB (P : OrthoPoly) : Bool :=
  rowConvexB P && colConvexB P

/-!
## Concrete counterclockwise polygons
-/

/-- Counterclockwise square. -/
def square : OrthoPoly where
  pts :=
    [(0, 0), (2, 0), (2, 2), (0, 2)]
  length_ge_four := by decide
  axis_edges := by decide
  alternating := by decide
  simple := by decide

/-- Counterclockwise L-shaped polygon. -/
def ell : OrthoPoly where
  pts :=
    [(0, 0), (3, 0), (3, 1),
     (1, 1), (1, 3), (0, 3)]
  length_ge_four := by decide
  axis_edges := by decide
  alternating := by decide
  simple := by decide

/-- Counterclockwise U-shaped polygon. -/
def uShape : OrthoPoly where
  pts :=
    [(0, 0), (3, 0), (3, 3), (2, 3),
     (2, 1), (1, 1), (1, 3), (0, 3)]
  length_ge_four := by decide
  axis_edges := by decide
  alternating := by decide
  simple := by decide

/-!
## Square checks
-/

example :
    turnSum (cornerWord square) = 4 := by
  decide

example :
    cycleWeight pairRR (cornerWord square) = 0 := by
  decide

example :
    noConsecutiveReflex (cornerWord square) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide

example :
    orthoConvexB square = true := by
  decide

example :
    insideB square 0 0 = true := by
  decide

example :
    insideB square 1 1 = true := by
  decide

example :
    insideB square 2 1 = false := by
  decide

example :
    insideB square (-1) 0 = false := by
  decide

/-!
## L-shaped polygon checks
-/

example :
    turnSum (cornerWord ell) = 4 := by
  decide

example :
    cycleWeight pairRR (cornerWord ell) = 0 := by
  decide

example :
    noConsecutiveReflex (cornerWord ell) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide

example :
    orthoConvexB ell = true := by
  decide

example :
    insideB ell 0 2 = true := by
  decide

example :
    insideB ell 2 0 = true := by
  decide

example :
    insideB ell 2 2 = false := by
  decide

example :
    insideB ell 1 1 = false := by
  decide

/-!
## U-shaped polygon checks
-/

example :
    turnSum (cornerWord uShape) = 4 := by
  decide

example :
    cycleWeight pairRR (cornerWord uShape) = 1 := by
  decide

example :
    ¬ noConsecutiveReflex (cornerWord uShape) := by
  intro h
  have hzero :=
    (noConsecutiveReflex_iff_noRR _).1 h
  have hone :
      cycleWeight pairRR (cornerWord uShape) = 1 := by
    decide
  omega

example :
    orthoConvexB uShape = false := by
  decide

example :
    insideB uShape 0 2 = true := by
  decide

example :
    insideB uShape 2 2 = true := by
  decide

example :
    insideB uShape 1 2 = false := by
  decide

example :
    insideB uShape 1 0 = true := by
  decide


def edgeWord (e : Bool × ℕ) : List Bool :=
  if e.1 then List.replicate e.2 false else List.replicate e.2 true

def faceWord4 (es : List (Bool × ℕ)) : List Bool :=
  es.flatMap (fun e => edgeWord e ++ [true])

def capOK (es : List (Bool × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 = true → e.2 ≤ 1

private theorem faceWord4_cons (e : Bool × ℕ) (es : List (Bool × ℕ)) :
    faceWord4 (e :: es) = (edgeWord e ++ [true]) ++ faceWord4 es := by
  simp [faceWord4]

private theorem noRRPath_cons_true (xs : List Bool)
    (h : noRRPath true xs true) :
    noRRPath true (true :: xs) true := by
  change (true || true) = true ∧ noRRPath true xs true
  exact ⟨rfl, h⟩

private theorem noRRPath_replicate_true (k : ℕ) (xs : List Bool)
    (h : noRRPath true xs true) :
    noRRPath true (List.replicate k true ++ xs) true := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        (noRRPath_cons_true (List.replicate k true ++ xs) ih)

private theorem noRRPath_true_faceWord4
    (es : List (Bool × ℕ)) (h : capOK es) :
    noRRPath true (faceWord4 es) true := by
  induction es with
  | nil =>
      simp [faceWord4, noRRPath]
  | cons e es ih =>
      have htail : capOK es := by
        intro x hx hr
        exact h x (by simp [hx]) hr
      have he : e.1 = true → e.2 ≤ 1 := by
        intro hr
        exact h e (by simp) hr
      have ih' : noRRPath true (faceWord4 es) true := ih htail
      rw [faceWord4_cons]
      rcases e with ⟨r, k⟩
      cases r with
      | false =>
          simpa [edgeWord, List.append_assoc] using
            (noRRPath_replicate_true k (true :: faceWord4 es)
              (noRRPath_cons_true (faceWord4 es) ih'))
      | true =>
          have hk : k ≤ 1 := he rfl
          have hk' : k = 0 ∨ k = 1 := by omega
          rcases hk' with hzero | hone
          · subst k
            simpa [edgeWord, noRRPath] using ih'
          · subst k
            simpa [edgeWord, noRRPath] using ih'

private theorem faceWord4_nil_or_append_true (es : List (Bool × ℕ)) :
    faceWord4 es = [] ∨ ∃ xs : List Bool, faceWord4 es = xs ++ [true] := by
  induction es with
  | nil =>
      left
      rfl
  | cons e es ih =>
      right
      rcases ih with hnil | ⟨xs, hxs⟩
      · exact ⟨edgeWord e, by rw [faceWord4_cons, hnil]; simp⟩
      · exact ⟨(edgeWord e ++ [true]) ++ xs, by
          rw [faceWord4_cons, hxs]
          simp only [List.append_assoc]⟩

private theorem noRRPath_append_true_iff (a b c : Bool) (xs : List Bool) :
    noRRPath a (xs ++ [true]) b ↔ noRRPath a (xs ++ [true]) c := by
  induction xs generalizing a with
  | nil =>
      simp [noRRPath]
  | cons x xs ih =>
      change ((a || x) = true ∧ noRRPath x (xs ++ [true]) b) ↔
        ((a || x) = true ∧ noRRPath x (xs ++ [true]) c)
      rw [ih x]

private theorem noConsecutiveReflex_of_path_true (xs : List Bool)
    (h : noRRPath true (xs ++ [true]) true) :
    noConsecutiveReflex (xs ++ [true]) := by
  cases xs with
  | nil =>
      simp [noConsecutiveReflex, noRRPath]
  | cons a rest =>
      change (true || a) = true ∧
        noRRPath a (rest ++ [true]) true at h
      change noRRPath a (rest ++ [true]) a
      exact (noRRPath_append_true_iff a true a rest).mp h.2

theorem noConsecutiveReflex_faceWord4
    (es : List (Bool × ℕ)) (h : capOK es) :
    noConsecutiveReflex (faceWord4 es) := by
  have hp := noRRPath_true_faceWord4 es h
  rcases faceWord4_nil_or_append_true es with hnil | ⟨xs, hxs⟩
  · rw [hnil]
    simp [noConsecutiveReflex]
  · rw [hxs] at hp ⊢
    exact noConsecutiveReflex_of_path_true xs hp

def bendRot (e : Bool × ℕ) : ℤ :=
  if e.1 then -(e.2 : ℤ) else (e.2 : ℤ)

private theorem turnSum_append_four (xs ys : List Bool) :
    turnSum (xs ++ ys) = turnSum xs + turnSum ys := by
  simp [turnSum, List.map_append, List.sum_append]

private theorem turnSum_replicate_four (b : Bool) (k : ℕ) :
    turnSum (List.replicate k b) = (k : ℤ) * turn b := by
  induction k with
  | zero =>
      simp [turnSum]
  | succ k ih =>
      calc
        turnSum (List.replicate (k + 1) b) =
            turn b + turnSum (List.replicate k b) := by
              simp only [List.replicate_succ, turnSum, List.map_cons, List.sum_cons]
        _ = turn b + (k : ℤ) * turn b := by rw [ih]
        _ = ((k + 1 : ℕ) : ℤ) * turn b := by push_cast; ring

private theorem turnSum_edgeWord (e : Bool × ℕ) :
    turnSum (edgeWord e) = bendRot e := by
  rcases e with ⟨r, k⟩
  cases r with
  | false =>
      change turnSum (List.replicate k true) = (k : ℤ)
      simpa [turn] using (turnSum_replicate_four true k)
  | true =>
      change turnSum (List.replicate k false) = -(k : ℤ)
      simpa [turn] using (turnSum_replicate_four false k)

theorem turnSum_faceWord4 (es : List (Bool × ℕ)) :
    turnSum (faceWord4 es) = (es.length : ℤ) + (es.map bendRot).sum := by
  induction es with
  | nil =>
      simp [faceWord4, turnSum]
  | cons e es ih =>
      have hstep :
          turnSum (faceWord4 (e :: es)) =
            turnSum (edgeWord e) + 1 + turnSum (faceWord4 es) := by
        rw [faceWord4_cons, turnSum_append_four, turnSum_append_four]
        simp [turnSum, turn]
      rw [hstep, turnSum_edgeWord, ih]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      ring

theorem convex_iff_balance_4regular
    (es : List (Bool × ℕ)) (h : capOK es)
    (hbal : (es.length : ℤ) + (es.map bendRot).sum = 4) :
    cycleWeight pairCC (faceWord4 es) = 4 ∧
    noConsecutiveReflex (faceWord4 es) := by
  have hn := noConsecutiveReflex_faceWord4 es h
  have hr : turnSum (faceWord4 es) = 4 := by
    rw [turnSum_faceWord4]
    exact hbal
  exact ⟨(four_convex_pairs_iff_no_consecutive_reflex
    (faceWord4 es) hr).2 hn, hn⟩

example : ¬ noConsecutiveReflex (faceWord4 [(true, 2), (false, 0)]) := by
  intro h
  have hzero := (noConsecutiveReflex_iff_noRR _).1 h
  have hone :
      cycleWeight pairRR (faceWord4 [(true, 2), (false, 0)]) = 1 := by
    decide
  omega

example : noConsecutiveReflex
    (faceWord4 [(false, 0), (false, 0), (false, 0), (false, 0)]) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide

example : noConsecutiveReflex
    (faceWord4 [(false, 1), (true, 1), (false, 1), (false, 0), (false, 1)]) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide
structure Slot where
  r : Bool
  k : ℕ
  flat : Bool

def slotWord (s : Slot) : List Bool :=
  edgeWord (s.r, s.k) ++ (if s.flat then [] else [true])

def faceWordG (ss : List Slot) : List Bool :=
  ss.flatMap slotWord

def capOKG (ss : List Slot) : Prop :=
  ∀ s ∈ ss, s.r = true → s.k ≤ 1

def startsF (b : List Bool) : Bool :=
  b.head? == some false

def endsF (b : List Bool) : Bool :=
  b.getLast? == some false

def pairPath {α : Type*} (P : α → α → Prop) (a : α) : List α → α → Prop
  | [], last => P a last
  | b :: bs, last => P a b ∧ pairPath P b bs last

def cycPairs {α : Type*} (P : α → α → Prop) : List α → Prop
  | [] => True
  | a :: rest => pairPath P a rest a

def junctionOK (b c : List Bool) : Prop :=
  ¬ (endsF b = true ∧ startsF c = true)

def blocks (ss : List Slot) : List (List Bool) :=
  (ss.map slotWord).filter (fun b => !b.isEmpty)

private def nearOK (a b : Bool) : Prop :=
  (a || b) = true

private def chainP {α : Type*} (P : α → α → Prop) (a : α) : List α → Prop
  | [] => True
  | b :: bs => P a b ∧ chainP P b bs

private def linP {α : Type*} (P : α → α → Prop) : List α → Prop
  | [] => True
  | a :: bs => chainP P a bs

private def lastP {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: bs => lastP b bs

private theorem chainP_append {α : Type*} (P : α → α → Prop)
    (a : α) (xs ys : List α) :
    chainP P a (xs ++ ys) ↔
      chainP P a xs ∧ chainP P (lastP a xs) ys := by
  induction xs generalizing a with
  | nil =>
      simp [chainP, lastP]
  | cons b bs ih =>
      change (P a b ∧ chainP P b (bs ++ ys)) ↔
        (P a b ∧ chainP P b bs) ∧ chainP P (lastP b bs) ys
      rw [ih b]
      tauto

private theorem pairPath_chainP {α : Type*} (P : α → α → Prop)
    (a last : α) (xs : List α) :
    pairPath P a xs last ↔
      chainP P a xs ∧ P (lastP a xs) last := by
  induction xs generalizing a with
  | nil =>
      simp [pairPath, chainP, lastP]
  | cons b bs ih =>
      change (P a b ∧ pairPath P b bs last) ↔
        (P a b ∧ chainP P b bs) ∧ P (lastP b bs) last
      rw [ih b]
      tauto

private theorem cycPairs_cons_iff {α : Type*} (P : α → α → Prop)
    (a : α) (xs : List α) :
    cycPairs P (a :: xs) ↔
      linP P (a :: xs) ∧ P (lastP a xs) a := by
  change pairPath P a xs a ↔
    chainP P a xs ∧ P (lastP a xs) a
  exact pairPath_chainP P a a xs

private theorem noRRPath_pairPath (a last : Bool) (xs : List Bool) :
    noRRPath a xs last ↔ pairPath nearOK a xs last := by
  induction xs generalizing a with
  | nil =>
      rfl
  | cons b bs ih =>
      change ((a || b) = true ∧ noRRPath b bs last) ↔
        (nearOK a b ∧ pairPath nearOK b bs last)
      change ((a || b) = true ∧ noRRPath b bs last) ↔
        ((a || b) = true ∧ pairPath nearOK b bs last)
      rw [ih b]

private theorem noConsecutiveReflex_cycPairs (xs : List Bool) :
    noConsecutiveReflex xs ↔ cycPairs nearOK xs := by
  cases xs with
  | nil =>
      simp [noConsecutiveReflex, cycPairs]
  | cons a as =>
      exact noRRPath_pairPath a a as

private theorem getLast?_cons_lastP {α : Type*} (a : α) (xs : List α) :
    (a :: xs).getLast? = some (lastP a xs) := by
  induction xs generalizing a with
  | nil =>
      rfl
  | cons b bs ih =>
      change (b :: bs).getLast? = some (lastP b bs)
      exact ih b

private theorem junctionOK_cons_cons (a b : Bool) (xs ys : List Bool) :
    junctionOK (a :: xs) (b :: ys) ↔ nearOK (lastP a xs) b := by
  have hlast := getLast?_cons_lastP a xs
  cases h : lastP a xs <;> cases b <;>
    simp [junctionOK, startsF, endsF, nearOK, hlast, h]

private theorem linP_append_near (xs ys : List Bool) :
    linP nearOK (xs ++ ys) ↔
      linP nearOK xs ∧ linP nearOK ys ∧ junctionOK xs ys := by
  cases xs with
  | nil =>
      simp [linP, junctionOK, endsF]
  | cons a as =>
      cases ys with
      | nil =>
          simp [linP, junctionOK, startsF]
      | cons b bs =>
          change chainP nearOK a (as ++ (b :: bs)) ↔
            chainP nearOK a as ∧ chainP nearOK b bs ∧
              junctionOK (a :: as) (b :: bs)
          rw [chainP_append, junctionOK_cons_cons]
          change
            (chainP nearOK a as ∧
              (nearOK (lastP a as) b ∧ chainP nearOK b bs)) ↔
            (chainP nearOK a as ∧ chainP nearOK b bs ∧
              nearOK (lastP a as) b)
          tauto

private theorem startsF_append_nonempty (xs ys : List Bool)
    (h : xs ≠ []) :
    startsF (xs ++ ys) = startsF xs := by
  cases xs with
  | nil =>
      contradiction
  | cons a as =>
      rfl

private theorem getLast?_append_nonempty {α : Type*}
    (xs ys : List α) (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil =>
              contradiction
          | cons y ys =>
              rfl
      | cons z zs =>
          change ((z :: zs) ++ ys).getLast? = ys.getLast?
          exact ih

private theorem endsF_append_nonempty (xs ys : List Bool)
    (hy : ys ≠ []) :
    endsF (xs ++ ys) = endsF ys := by
  unfold endsF
  rw [getLast?_append_nonempty xs ys hy]

private theorem startsF_flatten_cons
    (b : List Bool) (bs : List (List Bool))
    (hb : b ≠ []) :
    startsF ((b :: bs).flatten) = startsF b := by
  change startsF (b ++ bs.flatten) = startsF b
  exact startsF_append_nonempty b bs.flatten hb

private theorem endsF_flatten_cons
    (b : List Bool) (bs : List (List Bool)) :
    (∀ c ∈ bs, c ≠ []) →
      endsF ((b :: bs).flatten) = endsF (lastP b bs) := by
  induction bs generalizing b with
  | nil =>
      intro _
      change endsF (b ++ []) = endsF b
      simp
  | cons c cs ih =>
      intro hne
      have hc : c ≠ [] :=
        hne c (by simp)
      have hcs : ∀ d ∈ cs, d ≠ [] := by
        intro d hd
        exact hne d (by simp [hd])
      have ht : (c :: cs).flatten ≠ [] := by
        intro he
        have he' : c ++ cs.flatten = [] := he
        cases c with
        | nil =>
            exact hc rfl
        | cons x xs =>
            simp at he'
      change
        endsF (b ++ (c :: cs).flatten) =
          endsF (lastP c cs)
      rw [endsF_append_nonempty b (c :: cs).flatten ht]
      exact ih c hcs

private theorem junctionOK_flatten_cycle
    (b : List Bool) (bs : List (List Bool))
    (hb : b ≠ [])
    (hne : ∀ c ∈ bs, c ≠ []) :
    junctionOK ((b :: bs).flatten) ((b :: bs).flatten) ↔
      junctionOK (lastP b bs) b := by
  unfold junctionOK
  rw [
    endsF_flatten_cons b bs hne,
    startsF_flatten_cons b bs hb
  ]

private theorem cycPairs_near_iff (xs : List Bool) :
    cycPairs nearOK xs ↔
      linP nearOK xs ∧ junctionOK xs xs := by
  cases xs with
  | nil =>
      simp [cycPairs, linP, junctionOK, endsF]
  | cons a as =>
      rw [cycPairs_cons_iff, junctionOK_cons_cons]

private theorem linP_flatten_iff (bs : List (List Bool)) :
    (∀ b ∈ bs, b ≠ []) →
      (linP nearOK bs.flatten ↔
        (∀ b ∈ bs, linP nearOK b) ∧ linP junctionOK bs) := by
  induction bs with
  | nil =>
      intro _
      simp [linP]
  | cons b bs ih =>
      intro hne
      have hb : b ≠ [] :=
        hne b (by simp)
      have htail : ∀ c ∈ bs, c ≠ [] := by
        intro c hc
        exact hne c (by simp [hc])
      change
        linP nearOK (b ++ bs.flatten) ↔
          (∀ x ∈ b :: bs, linP nearOK x) ∧
            linP junctionOK (b :: bs)
      rw [linP_append_near, ih htail]
      cases bs with
      | nil =>
          simp [linP, chainP, junctionOK, startsF]
      | cons c cs =>
          have hc : c ≠ [] :=
            htail c (by simp)
          have hj :
              junctionOK b ((c :: cs).flatten) ↔
                junctionOK b c := by
            unfold junctionOK
            rw [startsF_flatten_cons c cs hc]
          rw [hj]
          simp only [linP, chainP]
          simp only [List.mem_cons, forall_eq_or_imp]
          tauto

private theorem noConsecutiveReflex_flatten_iff
    (bs : List (List Bool))
    (hne : ∀ b ∈ bs, b ≠ [])
    (hint : ∀ b ∈ bs, linP nearOK b) :
    noConsecutiveReflex bs.flatten ↔
      cycPairs junctionOK bs := by
  rw [noConsecutiveReflex_cycPairs, cycPairs_near_iff]
  rw [linP_flatten_iff bs hne]
  cases bs with
  | nil =>
      simp [cycPairs, linP, junctionOK, endsF]
  | cons b bs =>
      have hb : b ≠ [] :=
        hne b (by simp)
      have htail : ∀ c ∈ bs, c ≠ [] := by
        intro c hc
        exact hne c (by simp [hc])
      rw [junctionOK_flatten_cycle b bs hb htail]
      rw [cycPairs_cons_iff]
      have hint' :
          ∀ x ∈ b :: bs, linP nearOK x := hint
      constructor
      · intro hh
        exact ⟨hh.1.2, hh.2⟩
      · intro hh
        exact ⟨⟨hint', hh.1⟩, hh.2⟩

private theorem faceWordG_eq_flatten_blocks (ss : List Slot) :
    faceWordG ss = (blocks ss).flatten := by
  induction ss with
  | nil =>
      rfl
  | cons s ss ih =>
      have hl :
          faceWordG (s :: ss) =
            slotWord s ++ faceWordG ss := by
        simp [faceWordG]
      rw [hl, ih]
      cases hs : slotWord s with
      | nil =>
          simp [blocks, hs]
      | cons a as =>
          simp [blocks, hs]

private theorem blocks_nonempty (ss : List Slot) :
    ∀ b ∈ blocks ss, b ≠ [] := by
  intro b hb hn
  have hmem :
      b ∈ (ss.map slotWord).filter
        (fun x => !x.isEmpty) := hb
  have hkeep := (List.mem_filter.mp hmem).2
  subst b
  simp at hkeep

private theorem chainP_true_replicate (k : ℕ) :
    chainP nearOK true (List.replicate k true) := by
  induction k with
  | zero =>
      trivial
  | succ k ih =>
      change
        nearOK true true ∧
          chainP nearOK true (List.replicate k true)
      exact ⟨rfl, ih⟩

private theorem linP_true_replicate (k : ℕ) :
    linP nearOK (List.replicate k true) := by
  cases k with
  | zero =>
      trivial
  | succ k =>
      change
        chainP nearOK true (List.replicate k true)
      exact chainP_true_replicate k

private theorem linP_slotWord (s : Slot)
    (h : s.r = true → s.k ≤ 1) :
    linP nearOK (slotWord s) := by
  rcases s with ⟨r, k, flat⟩
  cases r with
  | false =>
      cases flat with
      | true =>
          simpa [slotWord, edgeWord] using
            linP_true_replicate k
      | false =>
          change
            linP nearOK
              (List.replicate k true ++ [true])
          rw [linP_append_near]
          refine ⟨linP_true_replicate k, ?_, ?_⟩
          · simp [linP, chainP]
          · simp [junctionOK, startsF]
  | true =>
      have hk : k ≤ 1 := h rfl
      have hk' : k = 0 ∨ k = 1 := by
        omega
      rcases hk' with hz | ho
      · subst k
        cases flat <;>
          simp [slotWord, edgeWord, linP, chainP]
      · subst k
        cases flat <;>
          simp [slotWord, edgeWord, linP, chainP, nearOK]

theorem noConsecutiveReflex_faceWordG_iff
    (ss : List Slot) (h : capOKG ss) :
    noConsecutiveReflex (faceWordG ss) ↔
      cycPairs junctionOK (blocks ss) := by
  rw [faceWordG_eq_flatten_blocks]
  apply noConsecutiveReflex_flatten_iff
    (blocks ss) (blocks_nonempty ss)
  intro b hb
  have hm : b ∈ ss.map slotWord :=
    (List.mem_filter.mp
      (show b ∈ blocks ss from hb)).1
  obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
  subst b
  exact linP_slotWord s (h s hs)

theorem turnSum_faceWordG (ss : List Slot) :
    turnSum (faceWordG ss) =
      ((ss.filter (fun s => !s.flat)).length : ℤ) +
        (ss.map (fun s => bendRot (s.r, s.k))).sum := by
  induction ss with
  | nil =>
      simp [faceWordG, turnSum]
  | cons s ss ih =>
      have hs :
          turnSum (slotWord s) =
            (if s.flat then 0 else 1) +
              bendRot (s.r, s.k) := by
        unfold slotWord
        rw [turnSum_append_four, turnSum_edgeWord]
        cases s.flat <;>
          simp [turnSum, turn, add_comm]
      have hstep :
          turnSum (faceWordG (s :: ss)) =
            turnSum (slotWord s) +
              turnSum (faceWordG ss) := by
        simp [faceWordG, turnSum_append_four]
      rw [hstep, hs, ih]
      cases hf : s.flat <;>
        simp [hf, Nat.cast_add, add_assoc, add_left_comm, add_comm]

theorem convex_iff_balance_junctions
    (ss : List Slot) (h : capOKG ss)
    (hbal :
      ((ss.filter (fun s => !s.flat)).length : ℤ) +
        (ss.map (fun s => bendRot (s.r, s.k))).sum = 4) :
    cycleWeight pairCC (faceWordG ss) = 4 ↔
      cycPairs junctionOK (blocks ss) := by
  have hr : turnSum (faceWordG ss) = 4 := by
    rw [turnSum_faceWordG]
    exact hbal
  exact
    (four_convex_pairs_iff_no_consecutive_reflex
      (faceWordG ss) hr).trans
      (noConsecutiveReflex_faceWordG_iff ss h)

private theorem lastP_true_replicate (k : ℕ) :
    lastP true (List.replicate k true) = true := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      change
        lastP true (List.replicate k true) = true
      exact ih

private theorem endsF_replicate_true (k : ℕ) :
    endsF (List.replicate k true) = false := by
  cases k with
  | zero =>
      rfl
  | succ k =>
      have hlast :
          (List.replicate (k + 1) true).getLast? =
            some true := by
        simpa [List.replicate_succ, lastP_true_replicate] using
          (getLast?_cons_lastP true (List.replicate k true))
      simp [endsF, hlast]

private theorem endsF_slotWord (s : Slot)
    (hcap : s.r = true → s.k ≤ 1)
    (hc : s.r = true → 0 < s.k → s.flat = false) :
    endsF (slotWord s) = false := by
  rcases s with ⟨r, k, flat⟩
  cases r with
  | false =>
      cases flat with
      | true =>
          simpa [slotWord, edgeWord] using
            endsF_replicate_true k
      | false =>
          change
            endsF (List.replicate k true ++ [true]) = false
          rw [
            endsF_append_nonempty
              (List.replicate k true) [true] (by simp)
          ]
          decide
  | true =>
      have hk : k ≤ 1 := hcap rfl
      have hk' : k = 0 ∨ k = 1 := by
        omega
      rcases hk' with hz | ho
      · subst k
        cases flat <;> decide
      · have hpos : 0 < k := by
          omega
        have hf : flat = false := hc rfl hpos
        subst k
        subst flat
        decide

private theorem pairPath_of_good_left
    {α : Type*} (P : α → α → Prop)
    (U : List α) (last : α)
    (h : ∀ a ∈ U, ∀ b, P a b) :
    ∀ (xs : List α) (a : α),
      a ∈ U →
      (∀ x ∈ xs, x ∈ U) →
      pairPath P a xs last := by
  intro xs
  induction xs with
  | nil =>
      intro a ha _
      exact h a ha last
  | cons b bs ih =>
      intro a ha hxs
      change P a b ∧ pairPath P b bs last
      constructor
      · exact h a ha b
      · apply ih b (hxs b (by simp))
        intro x hx
        exact hxs x (by simp [hx])

private theorem cycPairs_of_endsF_false
    (bs : List (List Bool))
    (h : ∀ b ∈ bs, endsF b = false) :
    cycPairs junctionOK bs := by
  cases bs with
  | nil =>
      trivial
  | cons b rest =>
      change pairPath junctionOK b rest b
      have hp :
          ∀ x ∈ b :: rest, ∀ y, junctionOK x y := by
        intro x hx y
        unfold junctionOK
        rw [h x hx]
        simp
      exact
        pairPath_of_good_left
          junctionOK (b :: rest) b hp rest b
          (by simp)
          (by
            intro x hx
            simp [hx])

theorem noConsecutiveReflex_of_reflex_then_corner
    (ss : List Slot)
    (h : capOKG ss)
    (hc :
      ∀ s ∈ ss,
        s.r = true →
        0 < s.k →
        s.flat = false) :
    noConsecutiveReflex (faceWordG ss) := by
  apply (noConsecutiveReflex_faceWordG_iff ss h).2
  apply cycPairs_of_endsF_false
  intro b hb
  have hm : b ∈ ss.map slotWord :=
    (List.mem_filter.mp
      (show b ∈ blocks ss from hb)).1
  obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
  subst b
  exact endsF_slotWord s (h s hs) (hc s hs)

example :
    ¬ noConsecutiveReflex
      (faceWordG
        [⟨true, 1, true⟩,
         ⟨false, 0, true⟩,
         ⟨true, 1, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩]) := by
  intro h
  have h0 :=
    (noConsecutiveReflex_iff_noRR _).1 h
  have h1 :
      cycleWeight pairRR
        (faceWordG
          [⟨true, 1, true⟩,
           ⟨false, 0, true⟩,
           ⟨true, 1, false⟩,
           ⟨false, 0, false⟩,
           ⟨false, 0, false⟩,
           ⟨false, 0, false⟩,
           ⟨false, 0, false⟩]) = 1 := by
    decide
  omega

example :
    noConsecutiveReflex
      (faceWordG
        [⟨true, 1, true⟩,
         ⟨false, 0, false⟩,
         ⟨true, 1, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩,
         ⟨false, 0, false⟩]) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide

example :
    (blocks
      [⟨false, 0, true⟩,
       ⟨true, 1, true⟩,
       ⟨false, 0, true⟩,
       ⟨false, 0, false⟩]).length = 2 := by
  decide

  def noConsecutiveConvex (xs : List Bool) : Prop :=
  noConsecutiveReflex (xs.map not)

private theorem turn_not_out (b : Bool) : turn (!b) = -turn b := by
  cases b <;> decide

theorem turnSum_map_not (xs : List Bool) :
    turnSum (xs.map not) = -turnSum xs := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      change turn (!a) + turnSum (xs.map not) =
        -(turn a + turnSum xs)
      rw [turn_not_out, ih]
      ring

private theorem pairCC_not_out (a b : Bool) :
    pairCC (!a) (!b) = pairRR a b := by
  cases a <;> cases b <;> decide

private theorem pairRR_not_out (a b : Bool) :
    pairRR (!a) (!b) = pairCC a b := by
  cases a <;> cases b <;> decide

private theorem pathWeight_map_not_out
    (u v : Bool → Bool → ℤ)
    (h : ∀ a b, u (!a) (!b) = v a b)
    (a last : Bool) (rest : List Bool) :
    pathWeight u (!a) (rest.map not) (!last) =
      pathWeight v a rest last := by
  induction rest generalizing a with
  | nil =>
      exact h a last
  | cons b bs ih =>
      change u (!a) (!b) +
          pathWeight u (!b) (bs.map not) (!last) =
        v a b + pathWeight v b bs last
      rw [h a b, ih b]

theorem cycleWeight_pairCC_map_not (xs : List Bool) :
    cycleWeight pairCC (xs.map not) = cycleWeight pairRR xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      change pathWeight pairCC (!a) (rest.map not) (!a) =
        pathWeight pairRR a rest a
      exact pathWeight_map_not_out pairCC pairRR pairCC_not_out a a rest

theorem cycleWeight_pairRR_map_not (xs : List Bool) :
    cycleWeight pairRR (xs.map not) = cycleWeight pairCC xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      change pathWeight pairRR (!a) (rest.map not) (!a) =
        pathWeight pairCC a rest a
      exact pathWeight_map_not_out pairRR pairCC pairRR_not_out a a rest

theorem four_caps_iff_no_consecutive_convex
    (xs : List Bool) (hrot : turnSum xs = -4) :
    cycleWeight pairRR xs = 4 ↔ noConsecutiveConvex xs := by
  have hrot' : turnSum (xs.map not) = 4 := by
    rw [turnSum_map_not, hrot]
    norm_num
  change cycleWeight pairRR xs = 4 ↔
    noConsecutiveReflex (xs.map not)
  rw [← cycleWeight_pairCC_map_not]
  exact four_convex_pairs_iff_no_consecutive_reflex (xs.map not) hrot'

def startsT (b : List Bool) : Bool := b.head? == some true

def endsT (b : List Bool) : Bool := b.getLast? == some true

def junctionOut (b c : List Bool) : Prop :=
  ¬ (endsT b = true ∧ startsT c = true)

def slotOKOut (s : Slot) : Prop :=
  s.r = false → s.k ≤ 1 ∧ (s.k = 1 → s.flat = true)

private theorem startsF_map_not_out (b : List Bool) :
    startsF (b.map not) = startsT b := by
  cases b with
  | nil => rfl
  | cons a as =>
      cases a <;> simp [startsF, startsT]

private theorem endsF_map_not_out (b : List Bool) :
    endsF (b.map not) = endsT b := by
  cases b with
  | nil => rfl
  | cons a as =>
      induction as generalizing a with
      | nil => cases a <;> decide
      | cons c cs ih =>
          change endsF ((c :: cs).map not) = endsT (c :: cs)
          exact ih c

private theorem junctionOK_map_not_out (b c : List Bool) :
    junctionOK (b.map not) (c.map not) ↔ junctionOut b c := by
  unfold junctionOK junctionOut
  rw [endsF_map_not_out, startsF_map_not_out]

private theorem pairPath_map_iff_out {α β : Type*}
    (P : β → β → Prop) (Q : α → α → Prop) (f : α → β)
    (h : ∀ a b, P (f a) (f b) ↔ Q a b)
    (a last : α) (rest : List α) :
    pairPath P (f a) (rest.map f) (f last) ↔
      pairPath Q a rest last := by
  induction rest generalizing a with
  | nil =>
      exact h a last
  | cons b bs ih =>
      change (P (f a) (f b) ∧ pairPath P (f b) (bs.map f) (f last)) ↔
        (Q a b ∧ pairPath Q b bs last)
      rw [h a b, ih b]

private theorem cycPairs_map_iff_out {α β : Type*}
    (P : β → β → Prop) (Q : α → α → Prop) (f : α → β)
    (h : ∀ a b, P (f a) (f b) ↔ Q a b)
    (xs : List α) :
    cycPairs P (xs.map f) ↔ cycPairs Q xs := by
  cases xs with
  | nil => simp [cycPairs]
  | cons a rest =>
      change pairPath P (f a) (rest.map f) (f a) ↔
        pairPath Q a rest a
      exact pairPath_map_iff_out P Q f h a a rest

private theorem flatten_map_not_out (bs : List (List Bool)) :
    bs.flatten.map not =
      (bs.map (fun b => b.map not)).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change (b ++ bs.flatten).map not =
        b.map not ++ (bs.map (fun b => b.map not)).flatten
      rw [List.map_append, ih]

private theorem split_reflex_blocks_out (bs : List (List Bool))
    (hne : ∀ b ∈ bs, b ≠ []) :
    noConsecutiveReflex bs.flatten ↔
      (∀ b ∈ bs, linP nearOK b) ∧ cycPairs junctionOK bs := by
  rw [noConsecutiveReflex_cycPairs, cycPairs_near_iff]
  rw [linP_flatten_iff bs hne]
  cases bs with
  | nil =>
      simp [cycPairs, linP, junctionOK, endsF]
  | cons b bs =>
      have hb : b ≠ [] := hne b (by simp)
      have htail : ∀ c ∈ bs, c ≠ [] := by
        intro c hc
        exact hne c (by simp [hc])
      rw [junctionOK_flatten_cycle b bs hb htail]
      rw [cycPairs_cons_iff]
      constructor
      · intro hh
        exact ⟨hh.1.1, ⟨hh.1.2, hh.2⟩⟩
      · intro hh
        exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩

private theorem linP_false_replicate_iff_out (k : ℕ) :
    linP nearOK (List.replicate k false) ↔ k ≤ 1 := by
  cases k with
  | zero => simp [linP]
  | succ k =>
      cases k with
      | zero => simp [linP, chainP]
      | succ k =>
          simp [linP, chainP, nearOK, List.replicate_succ]

private theorem linP_false_replicate_append_iff_out (k : ℕ) :
    linP nearOK (List.replicate k false ++ [false]) ↔ k = 0 := by
  cases k with
  | zero => simp [linP, chainP]
  | succ k =>
      cases k with
      | zero =>
          simp [linP, chainP, nearOK, List.replicate_succ]
      | succ k =>
          simp [linP, chainP, nearOK, List.replicate_succ]

private theorem linP_true_replicate_append_false_out (k : ℕ) :
    linP nearOK (List.replicate k true ++ [false]) := by
  cases k with
  | zero => simp [linP, chainP]
  | succ k =>
      change chainP nearOK true (List.replicate k true ++ [false])
      rw [chainP_append]
      constructor
      · exact chainP_true_replicate k
      · rw [lastP_true_replicate]
        simp [chainP, nearOK]

private theorem linP_slotWord_map_not_iff_out (s : Slot) :
    linP nearOK ((slotWord s).map not) ↔ slotOKOut s := by
  rcases s with ⟨r, k, flat⟩
  cases r with
  | true =>
      cases flat with
      | true =>
          simpa [slotWord, edgeWord, slotOKOut] using
            (linP_true_replicate k)
      | false =>
          simpa [slotWord, edgeWord, slotOKOut] using
            (linP_true_replicate_append_false_out k)
  | false =>
      cases flat with
      | true =>
          simpa [slotWord, edgeWord, slotOKOut] using
            (linP_false_replicate_iff_out k)
      | false =>
          have hn : (k ≤ 1 ∧ (k = 1 → False)) ↔ k = 0 := by
            constructor
            · rintro ⟨hk, hne⟩
              have hknot : k ≠ 1 := hne
              omega
            · intro hk
              subst k
              simp
          simpa [slotWord, edgeWord, slotOKOut, hn] using
            (linP_false_replicate_append_iff_out k)

private theorem map_not_nonempty_out (b : List Bool) (h : b ≠ []) :
    b.map not ≠ [] := by
  cases b with
  | nil => contradiction
  | cons a as => simp

private theorem slotWord_mem_blocks_out (ss : List Slot)
    (s : Slot) (hs : s ∈ ss) (hne : slotWord s ≠ []) :
    slotWord s ∈ blocks ss := by
  change slotWord s ∈ (ss.map slotWord).filter (fun b => !b.isEmpty)
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨s, hs, rfl⟩
  · cases hw : slotWord s with
    | nil => exact (hne hw).elim
    | cons a as => simp

private theorem all_good_blocks_iff_slots_out (ss : List Slot) :
    (∀ b ∈ (blocks ss).map (fun b => b.map not), linP nearOK b) ↔
      ∀ s ∈ ss, slotOKOut s := by
  constructor
  · intro hall s hs
    apply (linP_slotWord_map_not_iff_out s).mp
    by_cases he : slotWord s = []
    · simp [he, linP]
    · apply hall
      exact List.mem_map.mpr
        ⟨slotWord s, slotWord_mem_blocks_out ss s hs he, rfl⟩
  · intro hall b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hsc : c ∈ ss.map slotWord :=
      (List.mem_filter.mp (show c ∈ blocks ss from hc)).1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsc
    exact (linP_slotWord_map_not_iff_out s).mpr (hall s hs)

theorem noConsecutiveConvex_faceWordG_iff (ss : List Slot) :
    noConsecutiveConvex (faceWordG ss) ↔
      (∀ s ∈ ss, slotOKOut s) ∧
        cycPairs junctionOut (blocks ss) := by
  change noConsecutiveReflex ((faceWordG ss).map not) ↔ _
  rw [faceWordG_eq_flatten_blocks, flatten_map_not_out]
  have hne :
      ∀ b ∈ (blocks ss).map (fun b => b.map not), b ≠ [] := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact map_not_nonempty_out c (blocks_nonempty ss c hc)
  rw [split_reflex_blocks_out _ hne]
  rw [all_good_blocks_iff_slots_out]
  have hp : cycPairs junctionOK
        ((blocks ss).map (fun b => b.map not)) ↔
        cycPairs junctionOut (blocks ss) :=
    cycPairs_map_iff_out junctionOK junctionOut
      (fun b : List Bool => b.map not) junctionOK_map_not_out (blocks ss)
  rw [hp]

def balance (ss : List Slot) : ℤ :=
  ((ss.filter (fun s => !s.flat)).length : ℤ) +
    (ss.map (fun s => bendRot (s.r, s.k))).sum

theorem outer_convex_iff_balance_junctions (ss : List Slot)
    (hbal : ((ss.filter (fun s => !s.flat)).length : ℤ)
            + (ss.map (fun s => bendRot (s.r, s.k))).sum = -4) :
    cycleWeight pairRR (faceWordG ss) = 4 ↔
      (∀ s ∈ ss, slotOKOut s) ∧
        cycPairs junctionOut (blocks ss) := by
  have hr : turnSum (faceWordG ss) = -4 := by
    rw [turnSum_faceWordG]
    exact hbal
  exact (four_caps_iff_no_consecutive_convex (faceWordG ss) hr).trans
    (noConsecutiveConvex_faceWordG_iff ss)

private theorem endsT_append_nonempty_out (xs ys : List Bool)
    (hy : ys ≠ []) : endsT (xs ++ ys) = endsT ys := by
  unfold endsT
  rw [getLast?_append_nonempty xs ys hy]

private theorem endsT_slotWord_out (s : Slot) (hf : s.flat = false) :
    endsT (slotWord s) = true := by
  unfold slotWord
  rw [hf]
  change endsT (edgeWord (s.r, s.k) ++ [true]) = true
  rw [endsT_append_nonempty_out _ [true] (by simp)]
  decide

private theorem startsT_slotWord_iff_out (s : Slot)
    (hf : s.flat = false) :
    startsT (slotWord s) = false ↔ s.r = true ∧ 1 ≤ s.k := by
  rcases s with ⟨r, k, flat⟩
  cases flat with
  | true => contradiction
  | false =>
      cases r <;> cases k <;>
        simp [startsT, slotWord, edgeWord, List.replicate_succ]

private theorem lastP_mem_out {α : Type*} (a : α) (xs : List α) :
    lastP a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp [lastP]
  | cons b bs ih =>
      change lastP b bs ∈ a :: b :: bs
      exact List.mem_cons_of_mem a (ih b)

private theorem chainP_junctionOut_starts_out :
    ∀ (bs : List (List Bool)) (a : List Bool),
      endsT a = true →
      (∀ b ∈ bs, endsT b = true) →
      chainP junctionOut a bs →
      ∀ b ∈ bs, startsT b = false := by
  intro bs
  induction bs with
  | nil =>
      intro a ha hend hp b hb
      simp at hb
  | cons b rest ih =>
      intro a ha hend hp
      have hj : junctionOut a b := hp.1
      have hb : startsT b = false := by
        cases ht : startsT b with
        | false => rfl
        | true =>
            exfalso
            exact hj ⟨ha, ht⟩
      have hre : ∀ x ∈ rest, endsT x = true := by
        intro x hx
        exact hend x (by simp [hx])
      have hother := ih b (hend b (by simp)) hre hp.2
      intro x hx
      rcases List.mem_cons.mp hx with hxb | hxrest
      · subst x
        exact hb
      · exact hother x hxrest

private theorem startsT_false_of_cycPairs_out
    (bs : List (List Bool))
    (hend : ∀ b ∈ bs, endsT b = true)
    (hc : cycPairs junctionOut bs) :
    ∀ b ∈ bs, startsT b = false := by
  cases bs with
  | nil => simp
  | cons b rest =>
      have hcyc := (cycPairs_cons_iff junctionOut b rest).mp hc
      have hlast : endsT (lastP b rest) = true :=
        hend _ (lastP_mem_out b rest)
      have hstart : startsT b = false := by
        cases ht : startsT b with
        | false => rfl
        | true =>
            exfalso
            exact hcyc.2 ⟨hlast, ht⟩
      have hrest : ∀ x ∈ rest, endsT x = true := by
        intro x hx
        exact hend x (by simp [hx])
      have hstart_rest : ∀ x ∈ rest, startsT x = false :=
        chainP_junctionOut_starts_out rest b
          (hend b (by simp)) hrest hcyc.1
      intro x hx
      rcases List.mem_cons.mp hx with hxb | hxrest
      · subst x
        exact hstart
      · exact hstart_rest x hxrest

private theorem pairPath_of_startsT_false_out
    (last : List Bool) (hl : startsT last = false) :
    ∀ (rest : List (List Bool)) (a : List Bool),
      (∀ b ∈ rest, startsT b = false) →
        pairPath junctionOut a rest last := by
  intro rest
  induction rest with
  | nil =>
      intro a _
      change junctionOut a last
      simp [junctionOut, hl]
  | cons b bs ih =>
      intro a hr
      change junctionOut a b ∧ pairPath junctionOut b bs last
      constructor
      · simp [junctionOut, hr b (by simp)]
      · exact ih b (by
          intro x hx
          exact hr x (by simp [hx]))

private theorem cycPairs_of_startsT_false_out (bs : List (List Bool))
    (hs : ∀ b ∈ bs, startsT b = false) :
    cycPairs junctionOut bs := by
  cases bs with
  | nil => trivial
  | cons b rest =>
      change pairPath junctionOut b rest b
      apply pairPath_of_startsT_false_out b (hs b (by simp)) rest b
      intro x hx
      exact hs x (by simp [hx])

theorem noConsecutiveConvex_faceWordG_4regular (ss : List Slot)
    (hflat : ∀ s ∈ ss, s.flat = false) :
    noConsecutiveConvex (faceWordG ss) ↔
      ∀ s ∈ ss, s.r = true ∧ 1 ≤ s.k := by
  constructor
  · intro hconv s hs
    have hj : cycPairs junctionOut (blocks ss) :=
      ((noConsecutiveConvex_faceWordG_iff ss).mp hconv).2
    have hend : ∀ b ∈ blocks ss, endsT b = true := by
      intro b hb
      have hm : b ∈ ss.map slotWord :=
        (List.mem_filter.mp (show b ∈ blocks ss from hb)).1
      obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
      subst b
      exact endsT_slotWord_out t (hflat t ht)
    have hne : slotWord s ≠ [] := by
      simp [slotWord, hflat s hs]
    have hstart : startsT (slotWord s) = false :=
      startsT_false_of_cycPairs_out (blocks ss) hend hj
        (slotWord s) (slotWord_mem_blocks_out ss s hs hne)
    exact (startsT_slotWord_iff_out s (hflat s hs)).mp hstart
  · intro hall
    apply (noConsecutiveConvex_faceWordG_iff ss).mpr
    constructor
    · intro s hs
      have hr : s.r = true := (hall s hs).1
      simp [slotOKOut, hr]
    · apply cycPairs_of_startsT_false_out
      intro b hb
      have hm : b ∈ ss.map slotWord :=
        (List.mem_filter.mp (show b ∈ blocks ss from hb)).1
      obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
      subst b
      exact (startsT_slotWord_iff_out s (hflat s hs)).mpr (hall s hs)

private theorem cap_of_linP_slot_out (s : Slot)
    (h : linP nearOK (slotWord s)) :
    s.r = true → s.k ≤ 1 := by
  rcases s with ⟨r, k, flat⟩
  cases r with
  | false =>
      simp
  | true =>
      intro _
      have hrep : linP nearOK (List.replicate k false) := by
        have hp := (linP_append_near (List.replicate k false)
          (if flat then [] else [true])).mp
            (by simpa [slotWord, edgeWord] using h)
        exact hp.1
      exact (linP_false_replicate_iff_out k).mp hrep

theorem capOKG_of_noConsecutiveReflex (ss : List Slot) :
    noConsecutiveReflex (faceWordG ss) → capOKG ss := by
  intro h
  have hlin : linP nearOK (faceWordG ss) :=
    ((cycPairs_near_iff _).mp
      ((noConsecutiveReflex_cycPairs _).mp h)).1
  have hblocks : ∀ b ∈ blocks ss, linP nearOK b :=
    ((linP_flatten_iff (blocks ss) (blocks_nonempty ss)).mp
      (by simpa [faceWordG_eq_flatten_blocks] using hlin)).1
  intro s hs hr
  have hslot : linP nearOK (slotWord s) := by
    by_cases he : slotWord s = []
    · simp [he, linP]
    · exact hblocks (slotWord s) (slotWord_mem_blocks_out ss s hs he)
  exact cap_of_linP_slot_out s hslot hr

def ConvexRep (fs : List (List Slot)) (o : ℕ) : Prop :=
  ∀ i (hi : i < fs.length),
    (i ≠ o → balance fs[i] = 4 ∧
      noConsecutiveReflex (faceWordG fs[i])) ∧
    (i = o → balance fs[i] = -4 ∧
      noConsecutiveConvex (faceWordG fs[i]))

def FlowRep4 (fs : List (List Slot)) (o : ℕ) : Prop :=
  ∀ i (hi : i < fs.length),
    (i ≠ o → balance fs[i] = 4 ∧ capOKG fs[i]) ∧
    (i = o → balance fs[i] = -4 ∧
      ∀ s ∈ fs[i], s.r = true ∧ 1 ≤ s.k)

theorem convexRep_iff_flowRep4 (fs : List (List Slot)) (o : ℕ)
    (h4 : ∀ f ∈ fs, ∀ s ∈ f, s.flat = false) :
    ConvexRep fs o ↔ FlowRep4 fs o := by
  constructor
  · intro hconv i hi
    have hf : ∀ s ∈ fs[i], s.flat = false :=
      h4 (fs[i]) (List.getElem_mem hi)
    obtain ⟨hin, hout⟩ := hconv i hi
    constructor
    · intro hne
      obtain ⟨hb, hc⟩ := hin hne
      exact ⟨hb, capOKG_of_noConsecutiveReflex (fs[i]) hc⟩
    · intro heq
      obtain ⟨hb, hc⟩ := hout heq
      exact ⟨hb,
        (noConsecutiveConvex_faceWordG_4regular (fs[i]) hf).mp hc⟩
  · intro hflow i hi
    have hf : ∀ s ∈ fs[i], s.flat = false :=
      h4 (fs[i]) (List.getElem_mem hi)
    obtain ⟨hin, hout⟩ := hflow i hi
    constructor
    · intro hne
      obtain ⟨hb, hc⟩ := hin hne
      refine ⟨hb, noConsecutiveReflex_of_reflex_then_corner (fs[i]) hc ?_⟩
      intro s hs _ _
      exact hf s hs
    · intro heq
      obtain ⟨hb, hc⟩ := hout heq
      exact ⟨hb,
        (noConsecutiveConvex_faceWordG_4regular (fs[i]) hf).mpr hc⟩

example : balance
    [⟨true, 2, false⟩, ⟨true, 2, false⟩,
     ⟨true, 2, false⟩, ⟨true, 2, false⟩] = -4 := by
  decide

example : noConsecutiveConvex
    (faceWordG
      [⟨true, 2, false⟩, ⟨true, 2, false⟩,
       ⟨true, 2, false⟩, ⟨true, 2, false⟩]) := by
  unfold noConsecutiveConvex
  apply (noConsecutiveReflex_iff_noRR _).2
  decide

example : ¬ noConsecutiveConvex
    (faceWordG
      [⟨false, 0, false⟩, ⟨true, 2, false⟩,
       ⟨true, 2, false⟩, ⟨true, 2, false⟩]) := by
  intro h
  have hzero := (noConsecutiveReflex_iff_noRR _).1 h
  have hone : cycleWeight pairRR
      ((faceWordG
        [⟨false, 0, false⟩, ⟨true, 2, false⟩,
         ⟨true, 2, false⟩, ⟨true, 2, false⟩]).map not) = 1 := by
    decide
  omega

def prevFlats (ss : List Slot) : List Bool :=
  (ss.map Slot.flat).rotate ((ss.map Slot.flat).length - 1)

def critMask (ss : List Slot) : List Bool :=
  List.zipWith (fun a b => a || b) (ss.map Slot.flat) (prevFlats ss)

inductive Sgn
  | none
  | refl
  | conv
  deriving DecidableEq, Repr

def signOf (s : Slot) : Sgn :=
  if s.k = 0 then Sgn.none else if s.r then Sgn.refl else Sgn.conv

def pattern (ss : List Slot) : List (Option Sgn) :=
  List.zipWith (fun c s => if c then some (signOf s) else none)
    (critMask ss) ss

theorem length_critMask (ss : List Slot) :
    (critMask ss).length = ss.length := by
  simp only [critMask, prevFlats, List.length_zipWith,
    List.length_rotate, List.length_map, min_self]

private theorem count_rotate_one_fpt (xs : List Bool) :
    (xs.rotate (xs.length - 1)).count true = xs.count true := by
  exact (List.rotate_perm xs (xs.length - 1)).count_eq true

private theorem count_or_zip_le_fpt (as bs : List Bool) :
    (List.zipWith (fun a b => a || b) as bs).count true ≤
      as.count true + bs.count true := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
      cases bs with
      | nil => simp
      | cons b bs =>
          have h := ih bs
          simp only [List.zipWith_cons_cons, List.count_cons]
          cases a <;> cases b <;> simp <;> omega

private theorem count_flat_eq_filter_fpt (ss : List Slot) :
    (ss.map Slot.flat).count true =
      (ss.filter (fun s => s.flat)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      cases hs : s.flat <;>
        simp [List.count_cons, hs, ih]

theorem count_critMask_le (ss : List Slot) :
    (critMask ss).count true ≤
      2 * (ss.filter (fun s => s.flat)).length := by
  have hr : (prevFlats ss).count true =
      (ss.map Slot.flat).count true := by
    exact count_rotate_one_fpt (ss.map Slot.flat)
  calc
    (critMask ss).count true ≤
        (ss.map Slot.flat).count true + (prevFlats ss).count true := by
      exact count_or_zip_le_fpt (ss.map Slot.flat) (prevFlats ss)
    _ = 2 * (ss.filter (fun s => s.flat)).length := by
      rw [hr]
      simp only [count_flat_eq_filter_fpt, two_mul]

def canonSlot (g : Sgn) (fl : Bool) : Slot :=
  match g with
  | Sgn.none => ⟨false, 0, fl⟩
  | Sgn.refl => ⟨true, 1, fl⟩
  | Sgn.conv => ⟨false, 1, fl⟩

def canonIn (ss : List Slot) : List Slot :=
  List.zipWith
    (fun c s => if c then canonSlot (signOf s) s.flat
      else ⟨false, 0, s.flat⟩)
    (critMask ss) ss

def canonOut (ss : List Slot) : List Slot :=
  List.zipWith
    (fun c s => if c then canonSlot (signOf s) s.flat
      else ⟨true, 1, s.flat⟩)
    (critMask ss) ss

theorem canonSlot_flat (g : Sgn) (fl : Bool) :
    (canonSlot g fl).flat = fl := by
  cases g <;> rfl

theorem signOf_canonSlot (g : Sgn) (fl : Bool) :
    signOf (canonSlot g fl) = g := by
  cases g <;> simp [signOf, canonSlot]

private theorem canon_zip_congr_fpt
    (d : Bool → Slot) (cs : List Bool) (ss tt : List Slot)
    (hflat : ss.map Slot.flat = tt.map Slot.flat)
    (hp : List.zipWith
      (fun c s => if c then some (signOf s) else none) cs ss =
      List.zipWith
      (fun c s => if c then some (signOf s) else none) cs tt) :
    List.zipWith
      (fun c s => if c then canonSlot (signOf s) s.flat else d s.flat)
      cs ss =
    List.zipWith
      (fun c s => if c then canonSlot (signOf s) s.flat else d s.flat)
      cs tt := by
  induction cs generalizing ss tt with
  | nil => rfl
  | cons c cs ih =>
      cases ss with
      | nil =>
          cases tt with
          | nil => rfl
          | cons t tt => simp at hflat
      | cons s ss =>
          cases tt with
          | nil => simp at hflat
          | cons t tt =>
              simp only [List.map_cons, List.cons.injEq] at hflat
              obtain ⟨hfl, hfls⟩ := hflat
              simp only [List.zipWith_cons_cons, List.cons.injEq] at hp
              obtain ⟨hsg, hsgs⟩ := hp
              simp only [List.zipWith_cons_cons, List.cons.injEq]
              constructor
              · cases c with
                | false => simp [hfl]
                | true =>
                    have heq : signOf s = signOf t := by
                      simpa using hsg
                    simp [hfl, heq]
              · exact ih ss tt hfls hsgs

theorem canonIn_congr (ss ss' : List Slot)
    (hf : ss.map Slot.flat = ss'.map Slot.flat)
    (hp : pattern ss = pattern ss') :
    canonIn ss = canonIn ss' := by
  have hc : critMask ss = critMask ss' := by
    simp [critMask, prevFlats, hf]
  have hsign :
      List.zipWith
        (fun c s => if c then some (signOf s) else none)
        (critMask ss) ss =
      List.zipWith
        (fun c s => if c then some (signOf s) else none)
        (critMask ss) ss' := by
    simpa only [pattern, ← hc] using hp
  unfold canonIn
  rw [← hc]
  exact canon_zip_congr_fpt
    (fun fl => ⟨false, 0, fl⟩) (critMask ss) ss ss' hf hsign

theorem canonOut_congr (ss ss' : List Slot)
    (hf : ss.map Slot.flat = ss'.map Slot.flat)
    (hp : pattern ss = pattern ss') :
    canonOut ss = canonOut ss' := by
  have hc : critMask ss = critMask ss' := by
    simp [critMask, prevFlats, hf]
  have hsign :
      List.zipWith
        (fun c s => if c then some (signOf s) else none)
        (critMask ss) ss =
      List.zipWith
        (fun c s => if c then some (signOf s) else none)
        (critMask ss) ss' := by
    simpa only [pattern, ← hc] using hp
  unfold canonOut
  rw [← hc]
  exact canon_zip_congr_fpt
    (fun fl => ⟨true, 1, fl⟩) (critMask ss) ss ss' hf hsign

def lowerOK (ss : List Slot) : Prop :=
  ∀ p ∈ List.zip (critMask ss) ss,
    p.1 = false → p.2.r = true ∧ 1 ≤ p.2.k

-- The following locality consequences require explicit agreement with
-- the canonical representative; they do not assert unrestricted locality.
theorem inner_local_of_canonIn_eq (ss : List Slot)
    (hcanon : canonIn ss = ss) :
    noConsecutiveReflex (faceWordG ss) ↔
      noConsecutiveReflex (faceWordG (canonIn ss)) := by
  rw [hcanon]

theorem outer_local_of_canonOut_eq (ss : List Slot)
    (hcanon : canonOut ss = ss) (hlo : lowerOK ss) :
    noConsecutiveConvex (faceWordG ss) ↔
      lowerOK ss ∧
        noConsecutiveConvex (faceWordG (canonOut ss)) := by
  rw [hcanon]
  simp [hlo]

def FlowRepG (fs : List (List Slot)) (o : ℕ) : Prop :=
  ∀ i (hi : i < fs.length),
    (i ≠ o → balance fs[i] = 4 ∧ capOKG fs[i] ∧
      noConsecutiveReflex (faceWordG (canonIn fs[i]))) ∧
    (i = o → balance fs[i] = -4 ∧
      (∀ s ∈ fs[i], slotOKOut s) ∧
      lowerOK fs[i] ∧
      noConsecutiveConvex (faceWordG (canonOut fs[i])))

-- This bridge is conditional on the two locality equivalences; it does
-- not claim those equivalences without proofs.
theorem convexRep_iff_flowRepG_of_local
    (fs : List (List Slot)) (o : ℕ)
    (hin : ∀ i (hi : i < fs.length),
      noConsecutiveReflex (faceWordG fs[i]) ↔
        capOKG fs[i] ∧
          noConsecutiveReflex (faceWordG (canonIn fs[i])))
    (hout : ∀ i (hi : i < fs.length),
      noConsecutiveConvex (faceWordG fs[i]) ↔
        (∀ s ∈ fs[i], slotOKOut s) ∧
          lowerOK fs[i] ∧
          noConsecutiveConvex (faceWordG (canonOut fs[i]))) :
    ConvexRep fs o ↔ FlowRepG fs o := by
  constructor
  · intro hc i hi
    obtain ⟨hcI, hcO⟩ := hc i hi
    constructor
    · intro hne
      obtain ⟨hb, hh⟩ := hcI hne
      have hh' := (hin i hi).mp hh
      exact ⟨hb, hh'.1, hh'.2⟩
    · intro heq
      obtain ⟨hb, hh⟩ := hcO heq
      have hh' := (hout i hi).mp hh
      exact ⟨hb, hh'.1, hh'.2.1, hh'.2.2⟩
  · intro hc i hi
    obtain ⟨hcI, hcO⟩ := hc i hi
    constructor
    · intro hne
      obtain ⟨hb, hcap, hh⟩ := hcI hne
      exact ⟨hb, (hin i hi).mpr ⟨hcap, hh⟩⟩
    · intro heq
      obtain ⟨hb, hs, hlo, hh⟩ := hcO heq
      exact ⟨hb, (hout i hi).mpr ⟨hs, hlo, hh⟩⟩

theorem canonical_inner_congr_fpt (ss tt : List Slot)
    (hf : ss.map Slot.flat = tt.map Slot.flat)
    (hp : pattern ss = pattern tt) :
    noConsecutiveReflex (faceWordG (canonIn ss)) ↔
      noConsecutiveReflex (faceWordG (canonIn tt)) := by
  rw [canonIn_congr ss tt hf hp]

theorem canonical_outer_congr_fpt (ss tt : List Slot)
    (hf : ss.map Slot.flat = tt.map Slot.flat)
    (hp : pattern ss = pattern tt) :
    noConsecutiveConvex (faceWordG (canonOut ss)) ↔
      noConsecutiveConvex (faceWordG (canonOut tt)) := by
  rw [canonOut_congr ss tt hf hp]

-- A representation-level implication under explicit canonical agreement.
theorem convexRep_iff_flowRepG_of_fixed_reps
    (fs : List (List Slot)) (o : ℕ)
    (hci : ∀ f ∈ fs, canonIn f = f)
    (hco : ∀ f ∈ fs, canonOut f = f)
    (hlo : ∀ f ∈ fs, lowerOK f) :
    ConvexRep fs o ↔ FlowRepG fs o := by
  constructor
  · intro hc i hi
    have hmem : fs[i] ∈ fs := List.getElem_mem hi
    obtain ⟨hiC, hoC⟩ := hc i hi
    constructor
    · intro hne
      obtain ⟨hb, hv⟩ := hiC hne
      refine ⟨hb, capOKG_of_noConsecutiveReflex _ hv, ?_⟩
      simpa [hci _ hmem] using hv
    · intro heq
      obtain ⟨hb, hv⟩ := hoC heq
      have hs : ∀ s ∈ fs[i], slotOKOut s :=
        ((noConsecutiveConvex_faceWordG_iff _).mp hv).1
      refine ⟨hb, hs, hlo _ hmem, ?_⟩
      simpa [hco _ hmem] using hv
  · intro hf i hi
    have hmem : fs[i] ∈ fs := List.getElem_mem hi
    obtain ⟨hiF, hoF⟩ := hf i hi
    constructor
    · intro hne
      obtain ⟨hb, _, hv⟩ := hiF hne
      refine ⟨hb, ?_⟩
      simpa [hci _ hmem] using hv
    · intro heq
      obtain ⟨hb, _, _, hv⟩ := hoF heq
      refine ⟨hb, ?_⟩
      simpa [hco _ hmem] using hv

example :
    ¬ noConsecutiveReflex
      (faceWordG (canonIn
        [⟨true, 1, true⟩, ⟨true, 1, false⟩,
         ⟨false, 0, false⟩])) := by
  intro h
  have hz := (noConsecutiveReflex_iff_noRR _).mp h
  have hp : 0 < cycleWeight pairRR
      (faceWordG (canonIn
        [⟨true, 1, true⟩, ⟨true, 1, false⟩,
         ⟨false, 0, false⟩])) := by
    decide
  omega

example :
    noConsecutiveReflex
      (faceWordG (canonIn
        [⟨true, 1, true⟩, ⟨false, 0, false⟩,
         ⟨false, 0, false⟩])) := by
  apply (noConsecutiveReflex_iff_noRR _).2
  decide


namespace ConvexSP

-- A true letter makes a positive quarter-turn, and a false letter a
-- negative quarter-turn.
def turn : Bool → ℤ
  | true  => 1
  | false => -1

def turnSum (xs : List Bool) : ℤ := (xs.map turn).sum

-- Linear adjacency conditions.
def noFF (xs : List Bool) : Prop := List.Chain' (fun a b => (a || b) = true) xs
def noTT (xs : List Bool) : Prop := List.Chain' (fun a b => (a && b) = false) xs

-- The end of a possibly empty piece and the beginning of the next one.
def jFF (a b : Option Bool) : Prop := ¬ (a = some false ∧ b = some false)
def jTT (a b : Option Bool) : Prop := ¬ (a = some true ∧ b = some true)

-- Cyclic adjacency includes the closing edge.
def cycFF (xs : List Bool) : Prop := noFF xs ∧ jFF xs.getLast? xs.head?
def cycTT (xs : List Bool) : Prop := noTT xs ∧ jTT xs.getLast? xs.head?

-- Counts of consecutive equal letters.
def linFF : List Bool → ℕ
  | a :: b :: rest => (if a = false ∧ b = false then 1 else 0) + linFF (b :: rest)
  | _ => 0

def linTT : List Bool → ℕ
  | a :: b :: rest => (if a = true ∧ b = true then 1 else 0) + linTT (b :: rest)
  | _ => 0

def cycCountFF (xs : List Bool) : ℕ :=
  linFF xs + (if xs.getLast? = some false ∧ xs.head? = some false ∧ xs.length ≥ 2 then 1 else 0)
    + (if xs = [false] then 1 else 0)

-- Auxiliary one-sided estimates. The endpoint refinement is what makes
-- the bound sharp when the first letter has the opposite sign.
private theorem ff_basic : ∀ xs : List Bool,
    noFF xs → -1 ≤ turnSum xs ∧
      (xs.head? = some true → 0 ≤ turnSum xs) := by
  intro xs
  induction xs with
  | nil =>
      simp [turnSum]
  | cons a rest ih =>
      intro h
      cases rest with
      | nil =>
          cases a <;> simp [turnSum, turn]
      | cons b cs =>
          have hab : (a || b) = true := (List.chain'_cons.mp h).1
          have ht : noFF (b :: cs) := (List.chain'_cons.mp h).2
          have hi := ih ht
          cases a <;> cases b <;>
            simp_all [turnSum, turn] <;> omega

private theorem tt_basic : ∀ xs : List Bool,
    noTT xs → turnSum xs ≤ 1 ∧
      (xs.head? = some false → turnSum xs ≤ 0) := by
  intro xs
  induction xs with
  | nil =>
      simp [turnSum]
  | cons a rest ih =>
      intro h
      cases rest with
      | nil =>
          cases a <;> simp [turnSum, turn]
      | cons b cs =>
          have hab : (a && b) = false := (List.chain'_cons.mp h).1
          have ht : noTT (b :: cs) := (List.chain'_cons.mp h).2
          have hi := ih ht
          cases a <;> cases b <;>
            simp_all [turnSum, turn] <;> omega

private theorem noFF_reverse (xs : List Bool) :
    noFF xs.reverse ↔ noFF xs := by
  unfold noFF
  rw [List.chain'_reverse]
  change List.Chain' (fun a b : Bool => (b || a) = true) xs ↔
    List.Chain' (fun a b : Bool => (a || b) = true) xs
  have heq : (fun a b : Bool => (b || a) = true) =
      (fun a b : Bool => (a || b) = true) := by
    funext a b
    cases a <;> cases b <;> rfl
  rw [heq]

private theorem noTT_reverse (xs : List Bool) :
    noTT xs.reverse ↔ noTT xs := by
  unfold noTT
  rw [List.chain'_reverse]
  change List.Chain' (fun a b : Bool => (b && a) = false) xs ↔
    List.Chain' (fun a b : Bool => (a && b) = false) xs
  have heq : (fun a b : Bool => (b && a) = false) =
      (fun a b : Bool => (a && b) = false) := by
    funext a b
    cases a <;> cases b <;> rfl
  rw [heq]

private theorem turnSum_reverse (xs : List Bool) :
    turnSum xs.reverse = turnSum xs := by
  simp [turnSum]

private theorem first_false_of_sum (xs : List Bool) (h : noFF xs)
    (hs : turnSum xs = -1) : xs.head? = some false := by
  cases xs with
  | nil => simp [turnSum] at hs
  | cons a rest =>
      cases a with
      | false => rfl
      | true =>
          have hn : 0 ≤ turnSum (true :: rest) :=
            (ff_basic (true :: rest) h).2 rfl
          omega

private theorem first_true_of_sum (xs : List Bool) (h : noTT xs)
    (hs : turnSum xs = 1) : xs.head? = some true := by
  cases xs with
  | nil => simp [turnSum] at hs
  | cons a rest =>
      cases a with
      | true => rfl
      | false =>
          have hn : turnSum (false :: rest) ≤ 0 :=
            (tt_basic (false :: rest) h).2 rfl
          omega

-- A. Linear words.
theorem turnSum_ge_of_noFF (xs : List Bool) (h : noFF xs) :
    -1 ≤ turnSum xs := (ff_basic xs h).1

theorem ends_of_noFF_sum (xs : List Bool) (h : noFF xs)
    (hs : turnSum xs = -1) :
    xs.head? = some false ∧ xs.getLast? = some false := by
  refine ⟨first_false_of_sum xs h hs, ?_⟩
  have hr : noFF xs.reverse := (noFF_reverse xs).2 h
  have hsr : turnSum xs.reverse = -1 := by simpa [turnSum_reverse] using hs
  have he := first_false_of_sum xs.reverse hr hsr
  simpa using he

theorem turnSum_le_of_noTT (xs : List Bool) (h : noTT xs) :
    turnSum xs ≤ 1 := (tt_basic xs h).1

theorem ends_of_noTT_sum (xs : List Bool) (h : noTT xs)
    (hs : turnSum xs = 1) :
    xs.head? = some true ∧ xs.getLast? = some true := by
  refine ⟨first_true_of_sum xs h hs, ?_⟩
  have hr : noTT xs.reverse := (noTT_reverse xs).2 h
  have hsr : turnSum xs.reverse = 1 := by simpa [turnSum_reverse] using hs
  have he := first_true_of_sum xs.reverse hr hsr
  simpa using he

-- The extra condition in List.chain'_append says precisely that the
-- two optional endpoint letters are compatible.
private theorem jFF_iff (a b : Option Bool) :
    jFF a b ↔ ∀ x ∈ a, ∀ y ∈ b, (x || y) = true := by
  cases a with
  | none => simp [jFF]
  | some x =>
      cases b with
      | none => simp [jFF]
      | some y =>
          cases x <;> cases y <;> simp [jFF]

private theorem jTT_iff (a b : Option Bool) :
    jTT a b ↔ ∀ x ∈ a, ∀ y ∈ b, (x && y) = false := by
  cases a with
  | none => simp [jTT]
  | some x =>
      cases b with
      | none => simp [jTT]
      | some y =>
          cases x <;> cases y <;> simp [jTT]

-- B. Concatenation of linear paths.
theorem noFF_append (xs ys : List Bool) :
    noFF (xs ++ ys) ↔ noFF xs ∧ noFF ys ∧ jFF xs.getLast? ys.head? := by
  simp only [noFF, List.chain'_append, jFF_iff]

theorem noTT_append (xs ys : List Bool) :
    noTT (xs ++ ys) ↔ noTT xs ∧ noTT ys ∧ jTT xs.getLast? ys.head? := by
  simp only [noTT, List.chain'_append, jTT_iff]

theorem head?_append' (xs ys : List Bool) :
    (xs ++ ys).head? = xs.head?.or ys.head? := by
  exact List.head?_append

theorem getLast?_append' (xs ys : List Bool) :
    (xs ++ ys).getLast? = ys.getLast?.or xs.getLast? := by
  exact List.getLast?_append

theorem turnSum_append (xs ys : List Bool) :
    turnSum (xs ++ ys) = turnSum xs + turnSum ys := by
  simp [turnSum]

-- C. Closing a face, and cyclic rotation.
theorem cycFF_append (xs ys : List Bool) :
    cycFF (xs ++ ys) ↔
      noFF xs ∧ noFF ys ∧ jFF xs.getLast? ys.head? ∧
        jFF (ys.getLast?.or xs.getLast?) (xs.head?.or ys.head?) := by
  simp only [cycFF, noFF_append, List.getLast?_append, List.head?_append,
    and_assoc]

theorem cycTT_append (xs ys : List Bool) :
    cycTT (xs ++ ys) ↔
      noTT xs ∧ noTT ys ∧ jTT xs.getLast? ys.head? ∧
        jTT (ys.getLast?.or xs.getLast?) (xs.head?.or ys.head?) := by
  simp only [cycTT, noTT_append, List.getLast?_append, List.head?_append,
    and_assoc]

private theorem cycFF_append_comm (xs ys : List Bool) :
    cycFF (xs ++ ys) ↔ cycFF (ys ++ xs) := by
  cases xs <;> cases ys <;>
    simp [cycFF_append, jFF, Option.or, List.getLast?_cons] <;> tauto

private theorem cycTT_append_comm (xs ys : List Bool) :
    cycTT (xs ++ ys) ↔ cycTT (ys ++ xs) := by
  cases xs <;> cases ys <;>
    simp [cycTT_append, jTT, Option.or, List.getLast?_cons] <;> tauto

theorem cycFF_rotate (xs : List Bool) (n : ℕ) :
    cycFF (xs.rotate n) ↔ cycFF xs := by
  rw [List.rotate_eq_drop_append_take_mod]
  rw [cycFF_append_comm]
  simp only [List.take_append_drop]

theorem cycTT_rotate (xs : List Bool) (n : ℕ) :
    cycTT (xs.rotate n) ↔ cycTT xs := by
  rw [List.rotate_eq_drop_append_take_mod]
  rw [cycTT_append_comm]
  simp only [List.take_append_drop]

theorem turnSum_rotate (xs : List Bool) (n : ℕ) :
    turnSum (xs.rotate n) = turnSum xs := by
  rw [List.rotate_eq_drop_append_take_mod]
  rw [turnSum_append]
  have h := congrArg turnSum (List.take_append_drop (n % xs.length) xs)
  rw [turnSum_append] at h
  omega

-- D. Arcs of the exterior face.
theorem arc_le_one (xs ys : List Bool) (h : cycTT (xs ++ ys)) :
    turnSum xs ≤ 1 := by
  exact turnSum_le_of_noTT xs ((noTT_append xs ys).mp h.1).1

theorem arc_ge_neg_five (xs ys : List Bool) (h : cycTT (xs ++ ys))
    (hrot : turnSum (xs ++ ys) = -4) : -5 ≤ turnSum xs := by
  have hy : turnSum ys ≤ 1 :=
    arc_le_one ys xs ((cycTT_append_comm xs ys).mp h)
  rw [turnSum_append] at hrot
  omega

-- E. Spiralities: the pole-correction hypotheses provide the upper bound.
theorem internal_spirality
    (n1 n2 tu tv cu cv : ℚ)
    (h1 : -1 ≤ n1) (h2 : -1 ≤ n2)
    (hsum : n1 + n2 + tu + tv = -4)
    (htu : -2 ≤ tu) (htv : -2 ≤ tv)
    (hcu : 0 ≤ cu ∧ cu ≤ tu + 2)
    (hcv : 0 ≤ cv ∧ cv ≤ tv + 2) :
    -1 ≤ cu + n1 + cv ∧ cu + n1 + cv ≤ 1 := by
  constructor <;> linarith

theorem external_spirality
    (n1 n2 tu tv cu cv : ℚ)
    (h1 : -5 ≤ n1) (h2 : -5 ≤ n2)
    (hsum : n1 + n2 + tu + tv = -4)
    (htu : -2 ≤ tu) (htv : -2 ≤ tv)
    (hcu : 0 ≤ cu ∧ cu ≤ tu + 2)
    (hcv : 0 ≤ cv ∧ cv ≤ tv + 2) :
    -5 ≤ cu + n1 + cv ∧ cu + n1 + cv ≤ 5 := by
  constructor <;> linarith

theorem internal_spirality_words (P1 P2 : List Bool) (tu tv cu cv : ℚ)
    (h1 : noFF P1) (h2 : noFF P2)
    (hsum : (turnSum P1 : ℚ) + turnSum P2 + tu + tv = -4)
    (htu : -2 ≤ tu) (htv : -2 ≤ tv)
    (hcu : 0 ≤ cu ∧ cu ≤ tu + 2)
    (hcv : 0 ≤ cv ∧ cv ≤ tv + 2) :
    -1 ≤ cu + turnSum P1 + cv ∧ cu + turnSum P1 + cv ≤ 1 := by
  have hp1 : (-1 : ℚ) ≤ (turnSum P1 : ℚ) := by
    exact_mod_cast turnSum_ge_of_noFF P1 h1
  have hp2 : (-1 : ℚ) ≤ (turnSum P2 : ℚ) := by
    exact_mod_cast turnSum_ge_of_noFF P2 h2
  exact internal_spirality (turnSum P1 : ℚ) (turnSum P2 : ℚ)
    tu tv cu cv hp1 hp2 hsum htu htv hcu hcv

-- F. Cap counting on a nonempty exterior path.
def tEnds (ω : List Bool) : ℤ :=
  (if ω.head? = some true then 1 else 0) +
    (if ω.getLast? = some true then 1 else 0)

private theorem caps_formula_aux : ∀ ω : List Bool,
    ω ≠ [] → noTT ω →
      (linFF ω : ℤ) = -turnSum ω - 1 + tEnds ω := by
  intro ω
  induction ω with
  | nil =>
      intro hne
      exact (hne rfl).elim
  | cons a rest ih =>
      intro hne h
      cases rest with
      | nil =>
          cases a <;> norm_num [linFF, turnSum, turn, tEnds]
      | cons b cs =>
          have hab : (a && b) = false := (List.chain'_cons.mp h).1
          have ht : noTT (b :: cs) := (List.chain'_cons.mp h).2
          have hi := ih (by simp) ht
          cases a <;> cases b <;>
            simp_all [linFF, turnSum, turn, tEnds] <;> omega

theorem caps_formula (ω : List Bool) (hne : ω ≠ []) (h : noTT ω) :
    (linFF ω : ℤ) = -turnSum ω - 1 + tEnds ω :=
  caps_formula_aux ω hne h

-- On a nonempty cycle without TT, the endpoint correction is exactly one.
private theorem tt_endpoint_partition (ω : List Bool) (hne : ω ≠ [])
    (h : jTT ω.getLast? ω.head?) :
    tEnds ω +
      (if ω.getLast? = some false ∧ ω.head? = some false then 1 else 0) = 1 := by
  cases ω with
  | nil => contradiction
  | cons a rest =>
      simp only [tEnds, List.head?_cons, List.getLast?_cons] at *
      cases hb : rest.getLast?.getD a <;> cases a <;>
        simp_all [jTT]

theorem four_caps (xs : List Bool) (h : cycTT xs)
    (hrot : turnSum xs = -4) (hlen : 2 ≤ xs.length) :
    cycCountFF xs = 4 := by
  have hne : xs ≠ [] := by
    intro hz
    subst xs
    simp at hlen
  have hsingle : xs ≠ [false] := by
    intro hz
    subst xs
    simp at hlen
  have hcount := caps_formula xs hne h.1
  have hends := tt_endpoint_partition xs hne h.2
  unfold cycCountFF
  simp only [if_neg hsingle, add_zero]
  simp only [hlen, and_true]
  by_cases hb : xs.getLast? = some false ∧ xs.head? = some false
  · simp only [if_pos hb]
    have ht : tEnds xs = 0 := by simpa [hb] using hends
    omega
  · simp only [if_neg hb]
    have ht : tEnds xs = 1 := by simpa [hb] using hends
    omega

theorem cap_bounds (γ σ s : ℚ) (hγ : 0 ≤ γ)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hform : γ = -σ - 1 + s) :
    max 0 (|σ| - 1) ≤ γ ∧ γ ≤ |σ| + 1 := by
  rcases le_total 0 σ with hσ | hσ
  · rw [abs_of_nonneg hσ]
    constructor
    · apply max_le hγ
      linarith
    · linarith
  · rw [abs_of_nonpos hσ]
    constructor
    · apply max_le hγ
      linarith
    · linarith

-- G. Reversing a path and changing turn convention exchanges the two tests.
def mirror (w : List Bool) : List Bool := (w.reverse).map not

theorem noFF_mirror (w : List Bool) : noFF (mirror w) ↔ noTT w := by
  unfold noFF mirror noTT
  rw [List.chain'_map]
  rw [List.chain'_reverse]
  change List.Chain' (fun a b : Bool => ((!b) || (!a)) = true) w ↔
    List.Chain' (fun a b : Bool => (a && b) = false) w
  have heq : (fun a b : Bool => ((!b) || (!a)) = true) =
      (fun a b : Bool => (a && b) = false) := by
    funext a b
    cases a <;> cases b <;> rfl
  rw [heq]

private theorem chain_alternates_aux : ∀ w : List Bool,
    noFF w → noTT w → List.Chain' (fun a b => a ≠ b) w := by
  intro w
  induction w with
  | nil =>
      simp
  | cons a rest ih =>
      intro h1 h2
      cases rest with
      | nil => simp
      | cons b cs =>
          have hab1 : (a || b) = true := (List.chain'_cons.mp h1).1
          have hab2 : (a && b) = false := (List.chain'_cons.mp h2).1
          have ht1 : noFF (b :: cs) := (List.chain'_cons.mp h1).2
          have ht2 : noTT (b :: cs) := (List.chain'_cons.mp h2).2
          apply List.chain'_cons.mpr
          constructor
          · cases a <;> cases b <;> simp_all
          · exact ih ht1 ht2

theorem chain_alternates (w : List Bool) (h1 : noFF w) (h2 : noTT w) :
    List.Chain' (fun a b => a ≠ b) w :=
  chain_alternates_aux w h1 h2

theorem chain_turnSum (w : List Bool) (h1 : noFF w) (h2 : noTT w) :
    -1 ≤ turnSum w ∧ turnSum w ≤ 1 := by
  exact ⟨turnSum_ge_of_noFF w h1, turnSum_le_of_noTT w h2⟩

-- H. Executable closed examples.
example : noFF [true, false, true, false] ∧
    turnSum [true, false, true, false] = 0 := by decide

example : ¬ noFF [true, false, false, true] := by decide

example : cycTT [false, false, false, false] ∧
    cycCountFF [false, false, false, false] = 4 := by decide

end ConvexSP


end ConvexOrthogonal
