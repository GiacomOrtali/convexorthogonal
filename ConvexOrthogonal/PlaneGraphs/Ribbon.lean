import ConvexOrthogonal.PlaneGraphs.Sphere

/-!
# Local rotation orders for the incidence network (§3.4)

The darts of the subdivided input are the corner indices. Calling the
vertex rotation σ and the face order φ, the edge pairing is σ⁻¹φ.
We keep one orientation per input edge for indexing the new faces.
-/

namespace ConvexOrthogonal.Layout.Index
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

structure Ribbon where
  σ : Equiv.Perm C
  side : C → Bool
  vertices : Function.Surjective I.owner
  regions : Function.Surjective I.face
  vertex_orbit : ∀ i j, I.owner i = I.owner j ↔ Orbit σ i j
  face_orbit : ∀ i j, I.face i = I.face j ↔ Orbit I.next i j
  involutive : Function.Involutive (σ.symm ∘ I.next)
  opposite : ∀ i, side (σ.symm (I.next i)) = !(side i)

namespace Ribbon
variable {I} (R : I.Ribbon)

def partner (c : C) := R.σ.symm (I.next c)

@[simp] theorem partner_twice (c : C) : R.partner (R.partner c) = c := R.involutive c
@[simp] theorem side_partner (c : C) : R.side (R.partner c) = !(R.side c) := R.opposite c

abbrev Edge := {c : C // R.side c = false}
def edge (c : C) : R.Edge :=
  if h : R.side c = false then ⟨c,h⟩ else ⟨R.partner c, by simp [h]⟩

@[simp] theorem edge_partner (c : C) : R.edge (R.partner c) = R.edge c := by
  apply Subtype.ext
  cases h : R.side c <;> simp [edge,h]

@[simp] theorem edge_representative (e : R.Edge) : R.edge e.val = e := by
  simp [edge,e.property]

theorem edge_cases (c : C) : (R.edge c).val = c ∨ (R.edge c).val = R.partner c := by
  cases h : R.side c <;> simp [edge,h]

def split : C ≃ R.Edge × Bool where
  toFun c := (R.edge c, R.side c)
  invFun p := if p.2 then R.partner p.1.val else p.1.val
  left_inv c := by cases h : R.side c <;> simp [h,edge]
  right_inv := by
    rintro ⟨e,b⟩
    cases b <;> simp [e.property]

theorem edge_count [Fintype C] : Fintype.card C = Fintype.card R.Edge * 2 := by
  rw [Fintype.card_congr R.split, Fintype.card_prod, Fintype.card_bool]

inductive End where
  | fromV | toV | along | against | toF | fromF
  deriving DecidableEq

instance : Fintype End where
  elems := {.fromV,.toV,.along,.against,.toF,.fromF}
  complete := by intro x; cases x <;> simp

theorem end_count : Fintype.card End = 6 := by decide

abbrev Half (C : Type) := End × C

def across : Half C → Half C
  | (.fromV,c) => (.toV,c)
  | (.toV,c) => (.fromV,c)
  | (.along,c) => (.against,c)
  | (.against,c) => (.along,c)
  | (.toF,c) => (.fromF,c)
  | (.fromF,c) => (.toF,c)

theorem across_twice : Function.Involutive (across (C := C)) := by
  rintro ⟨t,c⟩
  cases t <;> rfl

theorem across_ne (x : Half C) : across x ≠ x := by
  obtain ⟨t,c⟩ := x
  cases t <;> simp [across]

variable (I)

def tail : Half C → Node V C F
  | (.fromV,c) => vertex (I.owner c)
  | (.toV,c) | (.along,c) | (.toF,c) => corner c
  | (.against,c) => corner (I.next c)
  | (.fromF,c) => collector (I.face c)

variable {I}

def turn : Equiv.Perm (Half C) where
  toFun
    | (.fromV,c) => (.fromV,R.σ.symm c)
    | (.toV,c) => (.along,c)
    | (.along,c) => (.toF,c)
    | (.toF,c) => (.against,I.next.symm c)
    | (.against,c) => (.toV,I.next c)
    | (.fromF,c) => (.fromF,I.next c)
  invFun
    | (.fromV,c) => (.fromV,R.σ c)
    | (.along,c) => (.toV,c)
    | (.toF,c) => (.along,c)
    | (.against,c) => (.toF,I.next c)
    | (.toV,c) => (.against,I.next.symm c)
    | (.fromF,c) => (.fromF,I.next.symm c)
  left_inv := by rintro ⟨t,c⟩; cases t <;> simp
  right_inv := by rintro ⟨t,c⟩; cases t <;> simp

theorem tail_turn (x : Half C) : tail I (R.turn x) = tail I x := by
  obtain ⟨t,c⟩ := x
  have ho : I.owner (R.σ.symm c) = I.owner c := by
    apply (R.vertex_orbit _ _).mpr
    simpa using (Orbit.step (σ := R.σ) (R.σ.symm c))
  cases t <;> simp [tail,turn,I.same_face,ho]

noncomputable def start : Node V C F → Half C :=
  Sum.elim (fun v => (.fromV,Function.surjInv R.vertices v))
    (Sum.elim (fun c => (.toV,c)) (fun q => (.fromF,Function.surjInv R.regions q)))

theorem tail_start (x : Node V C F) : tail I (R.start x) = x := by
  rcases x with v | c | q <;>
    simp [start, tail, vertex, corner, collector, Function.surjInv_eq]

theorem turn_to_start (x : Half C) : Orbit R.turn x (R.start (tail I x)) := by
  obtain ⟨t,c⟩ := x
  cases t with
  | fromV =>
    have h := (R.vertex_orbit c _).mp (Function.surjInv_eq R.vertices (I.owner c)).symm
    apply h.map (fun i => (End.fromV,i))
    intro i
    exact Orbit.symm (Relation.EqvGen.rel _ _ (by simp [turn]))
  | toV => exact .refl _
  | along => exact (Orbit.step (σ := R.turn) (.toV,c)).symm
  | toF =>
    exact ((Orbit.step (σ := R.turn) (.toV,c)).trans
      (Orbit.step (σ := R.turn) (.along,c))).symm
  | against => exact Orbit.step (σ := R.turn) (.against,c)
  | fromF =>
    have h := (R.face_orbit c _).mp (Function.surjInv_eq R.regions (I.face c)).symm
    apply h.map (fun i => (End.fromF,i))
    intro i
    exact Orbit.step (σ := R.turn) (.fromF,i)

theorem turn_orbit (x y : Half C) :
    tail I x = tail I y ↔ Orbit R.turn x y := by
  constructor
  · intro h
    have o := R.turn_to_start x
    rw [h] at o
    exact o.trans (R.turn_to_start y).symm
  · exact fun h => h.invariant _ R.tail_turn

end Ribbon
end ConvexOrthogonal.Layout.Index
