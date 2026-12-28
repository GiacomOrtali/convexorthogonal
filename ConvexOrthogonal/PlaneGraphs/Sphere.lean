import ConvexOrthogonal.PlaneGraphs.Spanning

/-!
# A rotation-system certificate for planarity (§§2 and 3.4)

A certificate records darts for an undirected support of a network.
Parallel copies, antiparallel copies and capacity-zero arcs are allowed.
The dart involution pairs opposite ends of each edge. Vertex and face
labels index exactly the cycles of the two relevant permutations.
For a connected support, Euler characteristic two is the combinatorial
criterion for an orientable genus-zero embedding. These definitions
do not appeal to a drawing routine or geometric realization theorem.
-/

namespace ConvexOrthogonal

def Orbit {X : Type} (σ : X → X) := Relation.EqvGen (fun i j => σ i = j)

namespace Orbit
variable {X Y : Type} {σ : X → X} {τ : Y → Y} {a b c : X}

theorem refl (a : X) : Orbit σ a a := Relation.EqvGen.refl _

theorem step (a : X) : Orbit σ a (σ a) := .rel _ _ rfl

theorem symm (h : Orbit σ a b) : Orbit σ b a := Relation.EqvGen.symm _ _ h

theorem trans (h : Orbit σ a b) (k : Orbit σ b c) : Orbit σ a c :=
  Relation.EqvGen.trans _ _ _ h k

theorem map (h : Orbit σ a b) (f : X → Y) (step : ∀ i, Orbit τ (f i) (f (σ i))) :
    Orbit τ (f a) (f b) := by
  induction h with
  | rel i j e => subst j; exact step _
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

theorem invariant (h : Orbit σ a b) (f : X → Y) (step : ∀ i, f (σ i) = f i) :
    f a = f b := by
  induction h with
  | rel i j e => subst j; exact (step _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

end Orbit

namespace Flow.Network
variable {V A : Type} (N : Network V A)

structure RotationMap (D F : Type) [Fintype V] [Fintype D] [Fintype F] where
  turn : Equiv.Perm D
  twin : D → D
  involutive : Function.Involutive twin
  no_fixed : ∀ x, twin x ≠ x
  tail : D → V
  face : D → F
  vertices : Function.Surjective tail
  regions : Function.Surjective face
  vertex_orbit : ∀ x y, tail x = tail y ↔ Orbit turn x y
  face_orbit : ∀ x y, face x = face y ↔ Orbit (turn ∘ twin) x y
  support : ∀ x y, N.Adjacent x y ↔ ∃ d, tail d = x ∧ tail (twin d) = y
  euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card D + 4

def Spherical [Fintype V] : Prop :=
  (∀ x y, N.Joined x y) ∧
  ∃ (D F : Type) (_ : Fintype D) (_ : Fintype F), Nonempty (N.RotationMap D F)

variable {N} {r : V}

theorem Adjacent.symm {x y : V} (h : N.Adjacent x y) : N.Adjacent y x := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.symm⟩

theorem Spanning.support (T : N.Spanning r) (M : ℝ) (x y : V) :
    (N.combine (T.artificial M)).Adjacent x y ↔ N.Adjacent x y := by
  constructor
  · rintro ⟨a,h⟩
    rcases a with a | b | b
    · exact ⟨a,h⟩
    · change (b.val = x ∧ T.parent b = y) ∨ (b.val = y ∧ T.parent b = x) at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact T.adjacent b
      · exact (T.adjacent b).symm
    · change (T.parent b = x ∧ b.val = y) ∨ (T.parent b = y ∧ b.val = x) at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (T.adjacent b).symm
      · exact T.adjacent b
  · rintro ⟨a,h⟩
    exact ⟨.inl a,h⟩

theorem Spherical.augment [Fintype V] (h : N.Spherical) (T : N.Spanning r) (M : ℝ) :
    (N.combine (T.artificial M)).Spherical := by
  obtain ⟨joined,D,F,iD,iF,⟨R⟩⟩ := h
  refine ⟨?_,D,F,iD,iF,⟨{ R with
    support := fun x y => (T.support M x y).trans (R.support x y) }⟩⟩
  intro x y
  induction joined x y with
  | rel x y h =>
    obtain ⟨a,h⟩ := h
    exact .rel _ _ ⟨.inl a,h⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

end Flow.Network
end ConvexOrthogonal
