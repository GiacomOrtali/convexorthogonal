import ConvexOrthogonal.Preliminaries.RotationSystem
import ConvexOrthogonal.SeriesParallel.States
import ConvexOrthogonal.GeneralBiconnected.ThreeCaps

/-! §4.1 de:19, le:20. An outer walk cut at its two pole visits.
Angles at these visits are measured before insertion of the outside darts.
No state or balance equation at the poles is required as an input. -/
namespace ConvexOrthogonal
variable {E : Type}

structure Side (E : Type) where
  start : Dart E
  rest : List (Dart E)

def Side.darts (p : Side E) := p.start :: p.rest
def Side.word (p : Side E) (s : Shape E) := s.turns p.start ++ s.boundary p.rest

def Side.measured (p : Side E) (s : Shape E) (angle : Dart E → Int) :=
  ∀ d ∈ p.rest, angle d = sectorSize (s.sector d)

theorem Side.rotation (p : Side E) (s : Shape E) (angle : Dart E → Int)
    (h : p.measured s angle) :
    Plane.walkRot s angle p.darts = (2 - angle p.start) + rot (p.word s) := by
  have eq : Plane.walkRot s angle p.rest =
      Plane.walkRot s (sectorSize ∘ s.sector) p.rest := by
    apply congrArg List.sum
    exact List.map_congr_left (fun d hd => by simp [h d hd])
  rw [Plane.walkRot_eq] at eq
  change 2 - angle p.start + rot (s.turns p.start) + Plane.walkRot s angle p.rest = _
  rw [eq, word, rot_append, Int.add_assoc]

/-- Combinatorial data extracted from an embedded partial representation.
Only incidence partitions and Euler are needed from the topology. -/
structure PartialShape (G : Plane E) where
  shape : Shape E
  angle : Dart E → Int
  left : Side E
  right : Side E
  kind : PairType
  partition : G.Partitions
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  sectors : ∀ l ∈ G.vertices, (l.map angle).sum = 4
  sizes : ∀ d ∈ Plane.darts G.edges, 1 ≤ angle d ∧ angle d ≤ 4
  internal : ∀ l ∈ G.inner, (∀ d ∈ l, angle d = sectorSize (shape.sector d)) ∧
    rot (shape.boundary l) = 4 ∧ CyclicNoPair .F (shape.boundary l)
  cut : G.outer = right.darts ++ left.darts
  left_measured : left.measured shape angle
  right_measured : right.measured shape angle
  left_ok : Admissible kind.left (left.word shape)
  right_ok : Admissible kind.right (right.word shape)

namespace PartialShape
variable {G : Plane E} (p : PartialShape G)
def L := p.left.word p.shape
def R := p.right.word p.shape
def alphaU := p.angle p.right.start
def alphaV := p.angle p.left.start

/-- le:20, the identity follows from the internal faces and Euler. -/
theorem balance : rot p.L + rot p.R + (2 - p.alphaU) + (2 - p.alphaV) = -4 := by
  have hf (l) (hl : l ∈ G.inner) : Plane.walkRot p.shape p.angle l = 4 := by
    obtain ⟨eq,hr,_⟩ := p.internal l hl
    rw [← hr, ← Plane.walkRot_eq]
    apply congrArg List.sum
    exact List.map_congr_left (fun d hd => by simp [eq d hd])
  have he := Plane.outer_rotation p.partition p.shape p.angle p.sectors hf p.euler
  rw [p.cut, show Plane.walkRot p.shape p.angle (p.right.darts ++ p.left.darts) =
    Plane.walkRot p.shape p.angle p.right.darts + Plane.walkRot p.shape p.angle p.left.darts by
      simp [Plane.walkRot], p.right.rotation _ _ p.right_measured,
    p.left.rotation _ _ p.left_measured] at he
  unfold L R alphaU alphaV
  omega

theorem rotation_sum : rot p.L + rot p.R ≤ 0 := by
  have hd (d) (hm : d ∈ p.right.darts ++ p.left.darts) : p.angle d ≤ 4 := by
    apply (p.sizes _ _).2
    exact p.partition.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨G.outer,by simp,by rwa [p.cut]⟩)
  have hu : p.alphaU ≤ 4 := hd _ (by simp [Side.darts])
  have hv : p.alphaV ≤ 4 := hd _ (by simp [Side.darts])
  have := p.balance
  omega

theorem le_20 :
    (-5 ≤ rot p.L ∧ rot p.L ≤ 5) ∧ (-5 ≤ rot p.R ∧ rot p.R ≤ 5) ∧
    (p.kind = .II → (-1 ≤ rot p.L ∧ rot p.L ≤ 1) ∧ (-1 ≤ rot p.R ∧ rot p.R ≤ 1)) := by
  have l : Realizable p.kind.left (summary p.L) := ⟨_,p.left_ok,rfl⟩
  have r : Realizable p.kind.right (summary p.R) := ⟨_,p.right_ok,rfl⟩
  have a : -5 ≤ rot p.L := l.lower
  have b : -5 ≤ rot p.R := r.lower
  have := p.rotation_sum
  refine ⟨by omega,by omega,fun he => ?_⟩
  rw [he] at l r
  have c : -1 ≤ rot p.L := Realizable.inner l
  have d : -1 ≤ rot p.R := Realizable.inner r
  omega

end PartialShape

/-- le:22, inheritance of linear tests under contiguous restriction. -/
theorem Admissible.infix_of {t : PathType} {w v : Word} (h : Admissible t w)
    (hv : List.IsInfix v w) : Admissible t v :=
  ⟨noPair_infix hv h.1,fun ht => Nat.le_trans (caps_infix_le hv) (h.2 ht)⟩

end ConvexOrthogonal
