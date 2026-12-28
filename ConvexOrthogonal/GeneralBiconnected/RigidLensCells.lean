import ConvexOrthogonal.GeneralBiconnected.RigidLensPorts
import ConvexOrthogonal.GeneralBiconnected.RigidPrices

/-! §§5.2–5.3. Construct the lens component with one quadrilateral
and zero, one or two stems. The placeholder records use the original
dart names as local identifiers. The angle lists and inside blocks
of the restored child are obtained by the reframe theorem. -/
namespace ConvexOrthogonal
namespace Oracle.LensCells
variable {D E : Type}

/-- Name a quadrilateral, its two exterior angles and the two pairs
of optional angles. Unused names are not read by the component. -/
def fromPorts (id : Fin 10 → D) (u v : PoleSpec (Dart E)) : LensCells D where
  w := id 0
  a := id 1
  z := id 2
  b := id 3
  x := id 4
  y := id 5
  U := if u.inside.length = 1 then some (id 6,id 7) else none
  V := if v.inside.length = 1 then some (id 8,id 9) else none

theorem degree_spec (u : PoleSpec (Dart E)) (a b : D)
    (bound : (u.inside ++ u.outside).length ≤ 4) (out : 2 ≤ u.outside.length) :
    u.inside.length = degree (if u.inside.length = 1 then some (a,b) else none) := by
  rw [List.length_append] at bound
  have pos := List.length_pos_of_ne_nil u.inside_ne
  split
  · assumption
  change _ = 2
  omega

end Oracle.LensCells

namespace SPQR.Cuts
open Oracle Mixed
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
  {G : Plane (Direction D.tree)} {x : TokenAt D} {r : G.Removal x}
  (c : Cuts D H) (z : RStar D r) (g : Labelled D G)
  (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
  (ref : LensRef D x.1) (id : Fin 10 → J)

noncomputable def rawLens : LensData.Raw J E where
  cells := LensCells.fromPorts id (c.ports ref.wire).1 (c.ports ref.wire).2
  graph := ref.base
  u := (c.ports ref.wire).1
  v := (c.ports ref.wire).2
  gu := (c.ports ref.wire).1
  gv := (c.ports ref.wire).2
  hu := c.outside_at z g ref.child.1 _
  hv := c.outside_at z g ref.child.1 _
  iu := ⟨rfl,.refl _⟩
  iv := ⟨rfl,.refl _⟩
  du := LensCells.degree_spec _ (id 6) (id 7)
    (c.port_bound degree _ _) (c.outside_at z g ref.child.1 _)
  dv := LensCells.degree_spec _ (id 8) (id 9)
    (c.port_bound degree _ _) (c.outside_at z g ref.child.1 _)
  portU := PoleSpec.initialPort _ (c.port_bound degree _ _)
  portV := PoleSpec.initialPort _ (c.port_bound degree _ _)
  role := ref.role

@[simp] theorem raw_query : (c.rawLens z g degree ref id).query = ref.query c.ports := rfl

theorem raw_ready {K : Type} {A : Oracle.Layout J K E}
    {u v : PoleSpec (Dart E)} {q : State u v}
    (loc : (LensCells.fromPorts id (c.ports ref.wire).1 (c.ports ref.wire).2).Located A)
    (avail : ref.ideal c.ports ≠ none) :
    (Component.lens (c.rawLens z g degree ref id).complete).Ready A q :=
  LensData.Raw.ready _ loc avail

end SPQR.Cuts
end ConvexOrthogonal
