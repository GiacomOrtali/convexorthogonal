import ConvexOrthogonal.PlaneGraphs.Tagged
import ConvexOrthogonal.PlaneGraphs.Simple

/-!
# Planarity after subdividing all arcs (§3.4)

Each old dart has one copy starting at the old vertex and one at
the new degree-two vertex. Every old face step becomes two steps.
-/
namespace ConvexOrthogonal.Flow.Network
variable {V A D F : Type} {N : Network V A}

theorem subdivide_joined (conn : ∀ x y, N.Joined x y) (x y) :
    N.subdivide.Joined x y := by
  have old (u v) : N.subdivide.Joined (.inl u) (.inl v) := by
    induction conn u v with
    | rel u v h =>
      obtain ⟨a,rfl,rfl⟩ := h
      exact .trans _ (.inr a) _ (.rel _ _ ⟨.inl a,rfl,rfl⟩) (.rel _ _ ⟨.inr a,rfl,rfl⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  have step (z) : ∃ v, N.subdivide.Joined (.inl v) z := by
    rcases z with v | a
    · exact ⟨v,.refl _⟩
    · exact ⟨N.src a,.rel _ _ ⟨.inl a,rfl,rfl⟩⟩
  obtain ⟨u,hu⟩ := step x
  obtain ⟨v,hv⟩ := step y
  exact .trans _ _ _ (.symm _ _ hu) (.trans _ _ _ (old u v) hv)

variable [Fintype V] [Fintype D] [Fintype F]
namespace RotationMap.Split
variable (R : N.RotationMap D F)

def turn : Equiv.Perm (D ⊕ D) where
  toFun := Sum.elim (Sum.inl ∘ R.turn) (Sum.inr ∘ R.twin)
  invFun := Sum.elim (Sum.inl ∘ R.turn.symm) (Sum.inr ∘ R.twin)
  left_inv := by rintro (d|d) <;> simp [R.involutive d]
  right_inv := by rintro (d|d) <;> simp [R.involutive d]

def face : D ⊕ D → F := Sum.elim R.face (R.face ∘ R.twin)

abbrev step : D ⊕ D → D ⊕ D := turn R ∘ Sum.swap

theorem face_step (x) : face R (step R x) = face R x := by
  rcases x with d | d
  · simp [face,step,turn,R.involutive d]
  · change R.face (R.turn d) = R.face (R.twin d)
    rw [R.face_orbit]
    have h := Orbit.step (σ := R.turn ∘ R.twin) (R.twin d)
    simpa [R.involutive d] using h.symm

def side : D ⊕ D → D := Sum.elim id R.twin

theorem face_side (x) : Orbit (step R) x (.inl (side R x)) := by
  rcases x with d | d
  · exact .refl _
  · exact Orbit.symm (Relation.EqvGen.rel _ _ (by simp [step,turn,side,R.involutive d]))

theorem face_orbit (x y) : face R x = face R y ↔ Orbit (step R) x y := by
  constructor
  · intro h
    have eq (z) : face R z = R.face (side R z) := by cases z <;> rfl
    rw [eq,eq] at h
    have old := (R.face_orbit _ _).mp h
    refine (face_side R x).trans ((old.map Sum.inl ?_).trans (face_side R y).symm)
    intro d
    exact (Orbit.step (σ := step R) (.inl d)).trans (Orbit.step (σ := step R) (.inr (R.twin d)))
  · exact fun h => h.invariant _ (face_step R)

variable {R} (L : R.Tags)

def tail : D ⊕ D → V ⊕ A := Sum.elim (Sum.inl ∘ R.tail) (Sum.inr ∘ L.arc)

theorem tail_turn (x) : tail L (turn R x) = tail L x := by
  rcases x with d | d
  · exact congrArg Sum.inl ((R.vertex_orbit _ _).mpr (Orbit.step d).symm)
  · exact congrArg Sum.inr (L.paired d)

theorem vertex_orbit (x y) : tail L x = tail L y ↔ Orbit (turn R) x y := by
  constructor
  · intro h
    rcases x with i | i <;> rcases y with j | j <;> simp [tail] at h
    · exact ((R.vertex_orbit _ _).mp h).map Sum.inl (fun d => Orbit.step (σ := turn R) (.inl d))
    · rcases L.distinct _ _ h with rfl | rfl
      · exact .refl _
      · exact Orbit.step (σ := turn R) (.inr i)
  · exact fun h => h.invariant _ (tail_turn L)

private theorem all_ends (a : A) (ha : ∃ d, L.arc d = a) :
    (∃ i, L.arc i = a ∧ R.tail i = N.src a) ∧ (∃ j, L.arc j = a ∧ R.tail j = N.dst a) := by
  obtain ⟨i,rfl⟩ := ha
  rcases L.ends i with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨⟨i,rfl,u.symm⟩,⟨_,L.paired _,v.symm⟩⟩
  · exact ⟨⟨_,L.paired _,u.symm⟩,⟨i,rfl,v.symm⟩⟩

theorem support (full : Function.Surjective L.arc) (x y) :
    N.subdivide.Adjacent x y ↔ ∃ z, tail L z = x ∧ tail L (Sum.swap z) = y := by
  constructor
  · rintro ⟨a,h⟩
    rcases a with a | a
    · obtain ⟨i,p,q⟩ := (all_ends L a (full a)).1
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨.inl i,congrArg Sum.inl q,congrArg Sum.inr p⟩
      · exact ⟨.inr i,congrArg Sum.inr p,congrArg Sum.inl q⟩
    · obtain ⟨i,p,q⟩ := (all_ends L a (full a)).2
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨.inr i,congrArg Sum.inr p,congrArg Sum.inl q⟩
      · exact ⟨.inl i,congrArg Sum.inl q,congrArg Sum.inr p⟩
  · have one (d) : N.subdivide.Adjacent (tail L (.inl d)) (tail L (.inr d)) := by
      rcases L.ends d with ⟨u,_⟩ | ⟨_,v⟩
      · exact ⟨.inl (L.arc d),.inl ⟨congrArg Sum.inl u,rfl⟩⟩
      · exact ⟨.inr (L.arc d),.inr ⟨rfl,congrArg Sum.inl v⟩⟩
    rintro ⟨d,rfl,rfl⟩
    rcases d with d|d
    · exact one d
    · exact (one d).symm

def map [Fintype A] (full : Function.Surjective L.arc) :
    N.subdivide.RotationMap (D ⊕ D) F where
  turn := turn R
  twin := Sum.swap
  involutive := by rintro (x|x) <;> rfl
  no_fixed := by rintro (x|x) <;> simp
  tail := tail L
  face := face R
  vertices := by
    rintro (v|a)
    · obtain ⟨x,rfl⟩ := R.vertices v
      exact ⟨.inl x,rfl⟩
    · obtain ⟨x,rfl⟩ := full a
      exact ⟨.inr x,rfl⟩
  regions := by
    intro f
    obtain ⟨i,rfl⟩ := R.regions f
    exact ⟨.inl i,rfl⟩
  vertex_orbit := vertex_orbit L
  face_orbit := face_orbit R
  support := support L full
  euler := by
    simp only [Fintype.card_sum]
    have := L.count full
    have := R.euler
    omega

end RotationMap.Split

theorem RotationMap.Tags.subdivide [Fintype A] {R : N.RotationMap D F} (L : R.Tags)
    (conn : ∀ x y, N.Joined x y) : N.subdivide.Spherical := by
  obtain ⟨D',F',iD,iF,R',L',all⟩ := L.cover Finset.univ
  have full : Function.Surjective L'.arc := fun a => all a (Finset.mem_univ _)
  exact ⟨subdivide_joined conn,_,_,_,_,⟨RotationMap.Split.map L' full⟩⟩

end ConvexOrthogonal.Flow.Network
