import ConvexOrthogonal.PlaneGraphs.Sphere

/-!
# Inserting one parallel copy in a spherical rotation system (§3.4)

The support map need only record one unoriented edge in each bundle
of parallel arcs. To subdivide every arc separately, we first restore
each missing copy. Insert one dart before d at its vertex and its
opposite immediately after the twin of d. This creates a new digon.
-/

namespace ConvexOrthogonal.Flow.Network
variable {V A D F : Type} [Fintype V] [Fintype D] [Fintype F] {N : Network V A}

namespace RotationMap

structure Tags (R : N.RotationMap D F) where
  arc : D → A
  paired : ∀ x, arc (R.twin x) = arc x
  distinct : ∀ x y, arc x = arc y → x = y ∨ R.twin x = y
  ends : ∀ x,
    (N.src (arc x) = R.tail x ∧ N.dst (arc x) = R.tail (R.twin x)) ∨
    (N.src (arc x) = R.tail (R.twin x) ∧ N.dst (arc x) = R.tail x)

namespace Insert
variable (R : N.RotationMap D F) (d : D)
abbrev Space (D : Type) := D ⊕ Bool

def twin : Space D → Space D
  | .inl x => .inl (R.twin x)
  | .inr b => .inr (!b)

theorem twice : Function.Involutive (twin R) := by
  rintro (x|b)
  · simp [twin,R.involutive x]
  · simp [twin]

def base : Space D → D
  | .inl x => x
  | .inr false => d
  | .inr true => R.twin d

def tail (x : Space D) := R.tail (base R d x)

theorem tail_twin (x : Space D) : tail R d (twin R x) = R.tail (R.twin (base R d x)) := by
  rcases x with x | (_|_)
  · rfl
  · rfl
  · exact congrArg R.tail (R.involutive d).symm

variable [DecidableEq D]

def mark (x : D) : Space D := if x = d then .inr false else .inl x

def rot : Space D → Space D
  | .inl x => if R.twin x = d then .inr true else mark d (R.turn x)
  | .inr false => .inl d
  | .inr true => mark d (R.turn (R.twin d))

theorem rotate_old (x : D) : rot R d (.inl (R.twin x)) =
    if x = d then .inr true else mark d (R.turn (R.twin x)) := by
  simp [rot,R.involutive x]

theorem rotation_onto : Function.Surjective (rot R d) := by
  have hit (x) : ∃ y, rot R d y = mark d x := by
    obtain ⟨z,rfl⟩ := R.turn.surjective x
    by_cases h : R.twin z = d
    · have h' : R.twin d = z := by rw [← h,R.involutive z]
      exact ⟨.inr true,by rw [rot,h']⟩
    · exact ⟨.inl z,by simp [rot,h]⟩
  rintro (x|(_|_))
  · by_cases h : x = d
    · exact ⟨.inr false,by rw [h]; rfl⟩
    · simpa [mark,h] using hit x
  · simpa [mark] using hit d
  · exact ⟨.inl (R.twin d),by simp [rotate_old]⟩

noncomputable def turn : Equiv.Perm (Space D) :=
  Equiv.ofBijective (rot R d)
    ⟨Finite.injective_iff_surjective.mpr (rotation_onto R d), rotation_onto R d⟩

@[simp] theorem turn_apply (x : Space D) : turn R d x = rot R d x := rfl

omit [DecidableEq D] in
private theorem turn_at (x) : R.tail (R.turn x) = R.tail x :=
  (R.vertex_orbit _ _).mpr (Orbit.step x).symm

theorem tail_mark (x) : tail R d (mark d x) = R.tail x := by
  unfold mark
  split
  next e => rw [e]; rfl
  next => rfl

theorem tail_turn (x) : tail R d (turn R d x) = tail R d x := by
  rcases x with x | (_|_)
  · rw [turn_apply,rot]
    split
    next h =>
      have he : R.twin d = x := by rw [← h,R.involutive x]
      exact congrArg R.tail he
    next => rw [tail_mark,turn_at]; rfl
  · rfl
  · rw [turn_apply,rot,tail_mark,turn_at]; rfl

private theorem unmark (x) : Orbit (turn R d) (mark d x) (.inl x) := by
  unfold mark
  split
  next e => rw [e]; exact Orbit.step (σ := turn R d) (.inr false)
  next => exact .refl _

private theorem to_twin : Orbit (turn R d) (.inl (R.twin d)) (.inr true) :=
  Relation.EqvGen.rel _ _ (by simp [rotate_old])

private theorem to_base (x) : Orbit (turn R d) x (.inl (base R d x)) := by
  rcases x with x | (_|_)
  · exact .refl _
  · exact Orbit.step (σ := turn R d) (.inr false)
  · exact (to_twin R d).symm

private theorem old_path (x) : Orbit (turn R d) (.inl x) (.inl (R.turn x)) := by
  have step : Orbit (turn R d) (.inl x) (mark d (R.turn x)) := by
    by_cases h : R.twin x = d
    · have hx : x = R.twin d := by rw [← h,R.involutive x]
      rw [hx]
      exact (to_twin R d).trans (Orbit.step (σ := turn R d) (.inr true))
    · exact Relation.EqvGen.rel _ _ (by simp [rot,h])
  exact step.trans (unmark _ _ _)

theorem vertex_orbit (x y) : tail R d x = tail R d y ↔ Orbit (turn R d) x y := by
  constructor
  · intro h
    have old := (R.vertex_orbit _ _).mp h
    exact (to_base R d x).trans ((old.map Sum.inl (old_path R d)).trans (to_base R d y).symm)
  · exact fun h => h.invariant _ (tail_turn R d)

def face : Space D → F ⊕ Unit
  | .inl x => if x = d then .inr () else .inl (R.face x)
  | .inr false => .inl (R.face d)
  | .inr true => .inr ()

theorem face_mark (x) : face R d (mark d x) = .inl (R.face x) := by
  by_cases h : x = d <;> simp [mark,h,face]

theorem face_step (x) :
    (turn R d ∘ twin R) (mark d x) = mark d ((R.turn ∘ R.twin) x) := by
  by_cases h : x = d
  · subst x
    simp [mark,twin,rot]
  · rw [mark,ite_eq_right h]
    simp [twin,rotate_old,h]

theorem digon : Orbit (turn R d ∘ twin R) (.inl d) (.inr true) :=
  Relation.EqvGen.rel _ _ (by simp [twin,rotate_old])

omit [Fintype D] in
theorem classify (x : Space D) :
    (∃ i, x = mark d i) ∨ x = .inl d ∨ x = .inr true := by
  rcases x with x | (_|_)
  · by_cases h : x = d
    · exact .inr (.inl (by rw [h]))
    · exact .inl ⟨x,by simp [mark,h]⟩
  · exact .inl ⟨d,by simp [mark]⟩
  · exact .inr (.inr rfl)

theorem face_turn (x) : face R d ((turn R d ∘ twin R) x) = face R d x := by
  rcases classify d x with ⟨i,rfl⟩ | rfl | rfl
  · rw [face_step,face_mark,face_mark]
    exact congrArg Sum.inl ((R.face_orbit _ _).mpr (Orbit.step i).symm)
  · simp [twin,rotate_old,face]
  · simp [twin,rot,face]

theorem face_orbit (x y) : face R d x = face R d y ↔ Orbit (turn R d ∘ twin R) x y := by
  constructor
  · intro h
    have h₀ : face R d (.inl d) = .inr () := by simp [face]
    have h₁ : face R d (.inr true) = .inr () := rfl
    rcases classify d x with ⟨i,rfl⟩ | rfl | rfl <;>
      rcases classify d y with ⟨j,rfl⟩ | rfl | rfl <;>
      simp [face_mark,h₀,h₁] at h
    · exact ((R.face_orbit _ _).mp h).map (mark d)
        (fun i => Relation.EqvGen.rel _ _ (face_step R d i))
    · exact .refl _
    · exact digon R d
    · exact (digon R d).symm
    · exact .refl _
  · exact fun h => h.invariant _ (face_turn R d)

noncomputable def map : N.RotationMap (Space D) (F ⊕ Unit) where
  turn := turn R d
  twin := twin R
  involutive := twice R
  no_fixed := by
    rintro (x|(_|_))
    · exact fun h => R.no_fixed x (Sum.inl.inj h)
    · simp [twin]
    · simp [twin]
  tail := tail R d
  face := face R d
  vertices := by
    intro x
    obtain ⟨i,rfl⟩ := R.vertices x
    exact ⟨.inl i,rfl⟩
  regions := by
    rintro (f|⟨⟩)
    · obtain ⟨i,rfl⟩ := R.regions f
      exact ⟨_,face_mark _ _ _⟩
    · exact ⟨.inr true,rfl⟩
  vertex_orbit := vertex_orbit R d
  face_orbit := face_orbit R d
  support := by
    intro x y
    rw [R.support]
    constructor
    · rintro ⟨e,u,v⟩
      exact ⟨.inl e,u,v⟩
    · rintro ⟨z,u,v⟩
      rw [tail_twin] at v
      exact ⟨base R d z,u,v⟩
  euler := by
    simp [Space]
    have := R.euler
    omega

end Insert
end RotationMap
end ConvexOrthogonal.Flow.Network
