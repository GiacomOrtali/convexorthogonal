import ConvexOrthogonal.PlaneGraphs.Sphere

/-!
# §5.4. Attach one pendant edge to a rotation map

The two ends of the new edge lie on one facial walk. Inserting that
detour adds a vertex and an edge, leaving the region count unchanged.
-/
namespace ConvexOrthogonal.Flow.Network
variable {V A D F : Type}

def pendant (N : Network V A) (v : V) : Network (V ⊕ Unit) (A ⊕ Unit) :=
  ⟨Sum.elim (Sum.inl ∘ N.src) (fun _ => .inl v),
    Sum.elim (Sum.inl ∘ N.dst) (fun _ => .inr ()),fun _ => 0⟩

namespace RotationMap
variable {N : Network V A} [Fintype V] [Fintype D] [Fintype F]
  (R : N.RotationMap D F) (p : D)

def extraTwin : D ⊕ Bool → D ⊕ Bool := Sum.map R.twin Bool.not

def extraTail : D ⊕ Bool → V ⊕ Unit :=
  Sum.elim (Sum.inl ∘ R.tail) (fun b => if b then .inr () else .inl (R.tail p))

def shrink : D ⊕ Bool → D := Sum.elim id (fun _ => R.twin p)

variable [DecidableEq D]

def extraTurn : Equiv.Perm (D ⊕ Bool) :=
  (Equiv.swap (.inl p) (.inr false)).trans (R.turn.sumCongr (Equiv.refl Bool))

theorem extra_old (x) : R.extraTurn p (.inl x) =
    if x = p then .inr false else .inl (R.turn x) := by
  by_cases h : x = p <;> simp [extraTurn,Equiv.swap_apply_def,h]

@[simp] theorem extra_out : R.extraTurn p (.inr false) = .inl (R.turn p) := by
  simp [extraTurn]

@[simp] theorem extra_back : R.extraTurn p (.inr true) = .inr true := by
  simp [extraTurn,Equiv.swap_apply_def]

theorem detour (x) :
    Orbit (R.extraTurn p) (.inl x) (.inl (R.turn x)) := by
  have h := Orbit.step (σ := R.extraTurn p) (.inl x)
  rw [extra_old] at h
  split at h
  next eq => subst x; exact h.trans (.rel _ _ (R.extra_out p))
  next => exact h

theorem detour_face (x) :
    Orbit (R.extraTurn p ∘ R.extraTwin) (.inl x) (.inl (R.turn (R.twin x))) := by
  let ψ := R.extraTurn p ∘ R.extraTwin
  have h := Orbit.step (σ := ψ) (.inl x)
  change Orbit ψ _ (R.extraTurn p (.inl (R.twin x))) at h
  rw [extra_old] at h
  split at h
  next eq =>
    rw [eq]
    exact h.trans ((Orbit.step (σ := ψ) (.inr false)).trans
      (.rel _ _ (R.extra_out p)))
  next => exact h

theorem extra_vertex (x y) :
    R.extraTail p x = R.extraTail p y ↔ Orbit (R.extraTurn p) x y := by
  have lead : Orbit (R.extraTurn p) (.inl p) (.inr false) :=
    .rel _ _ (by simp [extra_old])
  have old {a b} (e : R.tail a = R.tail b) :
      Orbit (R.extraTurn p) (.inl a) (.inl b) :=
    ((R.vertex_orbit _ _).mp e).map Sum.inl (R.detour p)
  constructor
  · intro h
    rcases x with a | (_|_) <;> rcases y with b | (_|_) <;>
      simp [extraTail] at h
    · exact old h
    · exact (old h).trans lead
    · exact lead.symm.trans (old h)
    · exact .refl _
    · exact .refl _
  · intro h
    apply h.invariant
    rintro (a | (_|_))
    · have eq := (R.vertex_orbit _ _).mpr (Orbit.step a)
      rw [extra_old]
      split <;> simp_all [extraTail]
    · have eq := (R.vertex_orbit _ _).mpr (Orbit.step p)
      simp [extraTail,eq.symm]
    · simp

theorem extra_region (x y) :
    R.face (R.shrink p x) = R.face (R.shrink p y) ↔ Orbit (R.extraTurn p ∘ R.extraTwin) x y := by
  let ψ := R.extraTurn p ∘ R.extraTwin
  have join : Orbit ψ (.inl (R.twin p)) (.inr false) :=
    .rel _ _ (by change R.extraTurn p (.inl (R.twin (R.twin p))) = _; simp [R.involutive p,extra_old])
  have link (a) : Orbit ψ (.inl (R.shrink p a)) a := by
    rcases a with a | (_|_)
    · exact .refl _
    · exact join
    · exact join.trans (Orbit.step (σ := ψ) (.inr false))
  constructor
  · intro h
    have old := ((R.face_orbit _ _).mp h).map (τ := ψ) Sum.inl (R.detour_face p)
    exact (link x).symm.trans (old.trans (link y))
  · intro h
    apply h.invariant (R.face ∘ R.shrink p)
    rintro (a | (_|_))
    · have eq := (R.face_orbit _ _).mpr (Orbit.step a)
      change R.face a = R.face (R.turn (R.twin a)) at eq
      change R.face (R.shrink p (R.extraTurn p (.inl (R.twin a)))) = R.face a
      rw [extra_old]
      split
      next e =>
        change R.face (R.twin p) = R.face a
        rw [← e,R.involutive]
      next => exact eq.symm
    · rfl
    · have eq := (R.face_orbit _ _).mpr (Orbit.step (R.twin p))
      change R.face (R.shrink p (R.extraTurn p (.inr false))) = R.face (R.twin p)
      rw [extra_out]
      simpa [Function.comp_def,R.involutive p,shrink] using eq.symm

end RotationMap
end ConvexOrthogonal.Flow.Network
