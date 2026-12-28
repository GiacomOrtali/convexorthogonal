import ConvexOrthogonal.SeriesParallel.ParallelGluing
import ConvexOrthogonal.SeriesParallel.RootRestriction

/-! §4.3, le:25. The single new internal face, admissibility of the
two exposed sides, and the complete parent state. -/
namespace ConvexOrthogonal.Parallel
open Join PartialShape

variable {D : Type} {au av bu bv a b : PoleSpec D}

def Accepted (x : State au av) (y : State bu bv) (s : State a b) : Prop :=
  ∃ tu tv, y.portU.Parallel x.portU s.portU tu ∧ x.portV.Parallel y.portV s.portV tv ∧
    x.kind.left = s.kind.left ∧ x.kind.right = .I ∧ y.kind.left = .I ∧ y.kind.right = s.kind.right ∧
    x.L = s.L ∧ y.R = s.R ∧ acceptFace .I (readFace .I x.R tv y.L tu) = true

variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {tu tv : Turn}

theorem accepted_iff (hx : p.HasState x) (hy : q.HasState y) :
    Accepted x y s ↔
    ∃ tu tv, y.portU.Parallel x.portU s.portU tu ∧ x.portV.Parallel y.portV s.portV tv ∧
      p.kind.left = s.kind.left ∧ p.kind.right = .I ∧ q.kind.left = .I ∧ q.kind.right = s.kind.right ∧
      summary p.L = s.L ∧ summary q.R = s.R ∧ Closed .I (face p.R tv q.L tu) := by
  unfold Accepted
  rw [← hx.1, ← hy.1, ← hx.2.1, ← hy.2.1, ← hx.2.2.1, ← hy.2.2.1]
  by_cases ha : p.kind.right = .I
  · by_cases hb : q.kind.left = .I
    · have h₁ : Admissible .I p.R := ha ▸ p.right_ok
      have h₂ : Admissible .I q.L := hb ▸ q.left_ok
      simp only [accept_face_iff _ _ h₁ h₂]
    · simp [hb]
  · simp [ha]

namespace Gluing
variable [DecidableEq E] (j : Gluing p q x y s tu tv)

theorem new_face :
    Closed .I (j.shape.boundary (p.right.darts ++ q.left.darts)) ↔
      Closed .I (face p.R tv q.L tu) := by
  have side (w : Side E) :
      j.shape.boundary w.darts = (j.shape.sector w.start).toList ++ w.word j.shape := by
    simp [Side.darts,Side.word,Shape.boundary,Shape.chunk,List.append_assoc]
  rw [Shape.boundary_append,side,side,j.atA.2.1,j.atB.2.1,
    (j.copyA.side j.A (.inr rfl)).1,(j.copyB.side j.B (.inl rfl)).1]
  have e : (tu.toList ++ p.right.word p.shape) ++ (tv.toList ++ q.left.word q.shape) =
      tu.toList ++ path p.R tv q.L := by simp [path,R,L,List.append_assoc]
  rw [e]
  exact ⟨fun h => h.rotate,fun h => h.rotate⟩

/-- Only the new face and the inherited types must be checked. The outer
rotation of this partial shape then follows from PartialShape.balance. -/
def combined (hl : p.kind.left = s.kind.left) (hr : q.kind.right = s.kind.right)
    (ok : Closed .I (face p.R tv q.L tu)) : PartialShape j.graph where
  shape := j.shape
  angle := j.angle
  left := p.left
  right := q.right
  kind := s.kind
  partition := j.partitions
  euler := j.euler
  sectors := j.vertex
  sizes := by
    intro d hd
    rcases List.mem_append.mp ((Plane.mem_darts _ _).mp hd) with he | he
    · refine j.copyA.sizes ?_ ?_ he
      · rw [j.atA.1]; have := sectorSize_bounds tu; omega
      · rw [j.atA.2.2]; have := j.atV.angle; omega
    · refine j.copyB.sizes ?_ ?_ he
      · rw [j.atB.2.2]; have := j.atU.angle; omega
      · rw [j.atB.1]; have := sectorSize_bounds tv; omega
  internal := by
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨?_,j.new_face.mpr ok⟩
      intro d hd
      rcases List.mem_append.mp hd with ha | hb
      · rcases List.mem_cons.mp ha with rfl | ha
        · rw [j.atA.1,j.atA.2.1]
        · exact (j.copyA.side j.A (.inr rfl)).2 d ha
      · rcases List.mem_cons.mp hb with rfl | hb
        · rw [j.atB.1,j.atB.2.1]
        · exact (j.copyB.side j.B (.inl rfl)).2 d hb
    rcases List.mem_append.mp hm with ha | hb
    · exact j.copyA.internal j.A ha
    · exact j.copyB.internal j.B hb
  cut := rfl
  left_measured := (j.copyA.side j.A (.inl rfl)).2
  right_measured := (j.copyB.side j.B (.inr rfl)).2
  left_ok := by rw [← hl,(j.copyA.side j.A (.inl rfl)).1]; exact p.left_ok
  right_ok := by rw [← hr,(j.copyB.side j.B (.inr rfl)).1]; exact q.right_ok

theorem state (hl : p.kind.left = s.kind.left) (hr : q.kind.right = s.kind.right)
    (ok : Closed .I (face p.R tv q.L tu)) (sl : summary p.L = s.L) (sr : summary q.R = s.R) :
    (j.combined hl hr ok).HasState s := by
  refine ⟨rfl,(congrArg summary (j.copyA.side j.A (.inl rfl)).1).trans sl,
    (congrArg summary (j.copyB.side j.B (.inr rfl)).1).trans sr,?_,?_⟩
  · exact j.mergedU.matches (j.combined hl hr ok) rfl (by simp [graph])
  · exact j.mergedV.matches (j.combined hl hr ok) rfl (by simp [graph])

end Gluing
end ConvexOrthogonal.Parallel
