import ConvexOrthogonal.Conclusions.InnerNetwork
import ConvexOrthogonal.PlaneGraphs.Ribbon

/-!
# Rotation after contracting the exterior radial arcs (§6)

For an internal corner the four darts remain. At an outer corner the
sole remaining dart pointing towards a vertex is now incident with the
outer collector. It is followed by the corresponding dart at the next
outer corner.
-/
namespace ConvexOrthogonal.Layout.Index
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

@[simp] theorem ty_next (c : C) : I.ty (I.next c) = I.ty c := congrArg I.kind (I.same_face _)
@[simp] theorem ty_prev (c : C) : I.ty (I.next.symm c) = I.ty c := by
  simpa only [Equiv.apply_symm_apply] using (I.ty_next (I.next.symm c)).symm

def innerNext : Equiv.Perm I.InnerCorner where
  toFun c := ⟨I.next c.val,by rw [I.ty_next,c.property]⟩
  invFun c := ⟨I.next.symm c.val,by rw [I.ty_prev,c.property]⟩
  left_inv := by intro c; simp
  right_inv := by intro c; simp

inductive InnerDart where
  | fromV (c : C)
  | toV (c : C)
  | along (c : I.InnerCorner)
  | against (c : I.InnerCorner)
  | toF (c : I.InnerCorner)
  | fromF (c : I.InnerCorner)

namespace InnerDart

def decode : (C ⊕ C ⊕ Arc I.InnerCorner) ≃ I.InnerDart where
  toFun := Sum.elim fromV (Sum.elim toV (Sum.elim along (Sum.elim against (Sum.elim toF fromF))))
  invFun
    | .fromV c => .inl c
    | .toV c => .inr (.inl c)
    | .along c => .inr (.inr (.inl c))
    | .against c => .inr (.inr (.inr (.inl c)))
    | .toF c => .inr (.inr (.inr (.inr (.inl c))))
    | .fromF c => .inr (.inr (.inr (.inr (.inr c))))
  left_inv := by rintro (c|c|c|c|c|c) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance [Fintype C] : Fintype I.InnerDart := Fintype.ofEquiv _ (decode I)

theorem count [Fintype C] : Fintype.card I.InnerDart =
    2 * Fintype.card C + 4 * Fintype.card I.InnerCorner := by
  rw [← Fintype.card_congr (decode I)]
  simp only [Arc, Fintype.card_sum]
  omega

variable {I}

def across : I.InnerDart → I.InnerDart
  | .fromV c => .toV c
  | .toV c => .fromV c
  | .along c => .against c
  | .against c => .along c
  | .toF c => .fromF c
  | .fromF c => .toF c

def tail : I.InnerDart → I.InnerNode
  | .fromV c => vertex (I.owner c)
  | .toV c => I.identify (corner c)
  | .along c | .toF c => corner c
  | .against c => corner (I.innerNext c)
  | .fromF c => collector (I.face c.val)

variable (I)

def radial (c : C) : I.InnerDart :=
  if h : I.ty c = .I then .fromF ⟨c,h⟩ else .toV c

theorem tail_radial (c : C) : tail (radial I c) = collector (I.face c) := by
  unfold radial
  split
  · rfl
  next h => simp [tail,corner,identify,h]

end InnerDart

namespace Ribbon
open InnerDart
variable {I} (R : I.Ribbon)

def innerTurn : Equiv.Perm I.InnerDart where
  toFun
    | .fromV c => .fromV (R.σ.symm c)
    | .toV c => if h : I.ty c = .I then .along ⟨c,h⟩ else .toV (I.next c)
    | .along c => .toF c
    | .against c => .toV (I.next c.val)
    | .toF c => .against (I.innerNext.symm c)
    | .fromF c => .fromF (I.innerNext c)
  invFun
    | .fromV c => .fromV (R.σ c)
    | .toV c => if h : I.ty c = .I then .against (I.innerNext.symm ⟨c,h⟩) else .toV (I.next.symm c)
    | .along c => .toV c.val
    | .against c => .toF (I.innerNext c)
    | .toF c => .along c
    | .fromF c => .fromF (I.innerNext.symm c)
  left_inv := by
    intro x
    cases x with
    | toV c => by_cases h : I.ty c = .I <;> simp [h]
    | against c => simp [c.property,innerNext]
    | _ => simp
  right_inv := by
    intro x
    cases x with
    | toV c => by_cases h : I.ty c = .I <;> simp [h,innerNext]
    | along c => simp [c.property]
    | _ => simp

theorem turn_radial (c : C) : R.innerTurn (radial I c) = radial I (I.next c) := by
  by_cases h : I.ty c = .I <;> simp [radial,h,innerTurn,innerNext]

theorem inner_tail_turn (x : I.InnerDart) :
    InnerDart.tail (R.innerTurn x) = InnerDart.tail x := by
  cases x with
  | fromV c =>
    have eq : I.owner (R.σ.symm c) = I.owner c := by
      apply (R.vertex_orbit _ _).mpr
      simpa using (Orbit.step (σ := R.σ) (R.σ.symm c))
    exact congrArg vertex eq
  | toV c =>
    by_cases h : I.ty c = .I <;>
      simp [innerTurn,h,InnerDart.tail,identify,corner,I.same_face]
  | along c => rfl
  | against c => simp [innerTurn,InnerDart.tail,corner,identify,innerNext,c.property]
  | toF c => simp [innerTurn,InnerDart.tail]
  | fromF c => exact congrArg collector (I.same_face c.val)

noncomputable def innerStart : I.InnerNode → I.InnerDart :=
  Sum.elim (fun v => .fromV (Function.surjInv R.vertices v))
    (Sum.elim (fun c => .toV c.val) (fun q => radial I (Function.surjInv R.regions q)))

theorem inner_tail_start (x : I.InnerNode) : InnerDart.tail (R.innerStart x) = x := by
  rcases x with v | c | q
  · simp [innerStart,InnerDart.tail,vertex,Function.surjInv_eq]
  · simp [innerStart,InnerDart.tail,corner,identify,c.property]
  · simp [innerStart,tail_radial,collector,Function.surjInv_eq]

theorem radial_start (c : C) :
    Orbit R.innerTurn (radial I c) (R.innerStart (collector (I.face c))) := by
  have h := (R.face_orbit c _).mp (Function.surjInv_eq R.regions (I.face c)).symm
  exact h.map (radial I) (fun i => Relation.EqvGen.rel _ _ (R.turn_radial i))

theorem inner_corner_step (c : I.InnerCorner) :
    Orbit R.innerTurn (.toV c.val) (.along c) :=
  Relation.EqvGen.rel _ _ (by simp [innerTurn,c.property])

theorem inner_to_start (x : I.InnerDart) :
    Orbit R.innerTurn x (R.innerStart (InnerDart.tail x)) := by
  cases x with
  | fromV c =>
    have h := (R.vertex_orbit c _).mp (Function.surjInv_eq R.vertices (I.owner c)).symm
    apply h.map (fun i => InnerDart.fromV i)
    intro i
    exact Orbit.symm (Relation.EqvGen.rel _ _ (by simp [innerTurn]))
  | toV c =>
    by_cases h : I.ty c = .I
    · simp [InnerDart.tail,identify,corner,h,innerStart]
      exact .refl _
    · simpa [radial,h,InnerDart.tail,identify,corner] using R.radial_start c
  | along c => exact (R.inner_corner_step c).symm
  | against c => exact Orbit.step (σ := R.innerTurn) (.against c)
  | toF c =>
    exact ((R.inner_corner_step c).trans (Orbit.step (σ := R.innerTurn) (.along c))).symm
  | fromF c => simpa [radial,c.property,InnerDart.tail] using R.radial_start c.val

theorem inner_turn_orbit (x y : I.InnerDart) :
    InnerDart.tail x = InnerDart.tail y ↔ Orbit R.innerTurn x y := by
  constructor
  · intro h
    have o := R.inner_to_start x
    rw [h] at o
    exact o.trans (R.inner_to_start y).symm
  · exact fun h => h.invariant _ R.inner_tail_turn

end Ribbon
end ConvexOrthogonal.Layout.Index
