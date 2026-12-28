import ConvexOrthogonal.GeneralBiconnected.Lens

/-!
§5.2 `le:lens-gadgets`, the lens itself. Start from the four internal
rotations, the sector equations at the two degree-two vertices and the
angle conditions at both attachments. Derive the precise output relation
of the bend-free quadrilateral. This does not assume realizability or
equality of costs for the child represented by the lens.
-/
namespace ConvexOrthogonal.Lens
open Letter

/-- At w or z the attachment has either two boundary sectors or no such
sectors when identified with a pole. In the latter case the two `none`
positions contribute no letters. -/
def Attachment (degree : Nat) (inside incoming outgoing : Option Letter) : Prop :=
  (degree = 1 ∧ sectorSize inside + sectorSize incoming + sectorSize outgoing = 4) ∨
  (degree = 2 ∧ incoming = none ∧ outgoing = none)

/-- Label the quadrilateral w-a-z-b in cyclic order. R goes via a, L via b. -/
def Produces (du dv : Nat) (s : Summary × Summary) : Prop :=
  ∃ (w a z b x y lu ru rv lv : Option Letter),
    entryRot w + entryRot a + entryRot z + entryRot b = 4 ∧
    sectorSize a + sectorSize x = 4 ∧ sectorSize b + sectorSize y = 4 ∧
    Attachment du w lu ru ∧ Attachment dv z rv lv ∧
    s = (summary (strip [lv,y,lu]), summary (strip [ru,x,rv]))

private theorem rot_upper (x : Option Letter) : entryRot x ≤ 1 := by
  have := sectorSize_bounds x
  unfold sectorSize at this
  omega

private theorem right_corner (x : Option Letter) (h : entryRot x = 1) : x = some T := by
  revert h
  match x with | none | some .T | some .F => decide

private theorem opposite_corner (x : Option Letter) (h : sectorSize (some T) + sectorSize x = 4) :
    x = some F := by
  revert h
  match x with | none | some .T | some .F => decide

theorem four_right {w a z b : Option Letter}
    (h : entryRot w + entryRot a + entryRot z + entryRot b = 4) :
    w = some T ∧ a = some T ∧ z = some T ∧ b = some T := by
  have := rot_upper w
  have := rot_upper a
  have := rot_upper z
  have := rot_upper b
  exact ⟨right_corner w (by omega), right_corner a (by omega),
    right_corner z (by omega), right_corner b (by omega)⟩

abbrev Sectors := Option Letter × Option Letter

def choices : Nat → List Sectors
  | 1 => [(some T, none), (none, some T)]
  | 2 => [(none, none)]
  | _ => []

private theorem choices_iff (d : Nat) (x y : Option Letter) :
    Attachment d (some T) x y ↔ (x,y) ∈ choices d := by
  match d with
  | 0 => simp [choices, Attachment]
  | 1 =>
    match x, y with
    | none, none | none, some .T | none, some .F
    | some .T, none | some .T, some .T | some .T, some .F
    | some .F, none | some .F, some .T | some .F, some .F =>
      simp [Attachment, choices, sectorSize, entryRot, Letter.val]
  | 2 => simp [choices, Attachment]
  | _ + 3 => simp [choices, Attachment]

def outputs (du dv : Nat) : List (Summary × Summary) :=
  (choices du).flatMap (fun u => (choices dv).map (fun v =>
    (summary (strip [v.2, some F, u.1]), summary (strip [u.2, some F, v.1]))))

theorem produces_outputs (du dv : Nat) (s : Summary × Summary) :
    Produces du dv s ↔ s ∈ outputs du dv := by
  rw [outputs, List.mem_flatMap]
  constructor
  · rintro ⟨w, a, z, b, x, y, lu, ru, rv, lv, h, hx, hy, hu, hv, hs⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := four_right h
    obtain rfl := opposite_corner x hx
    obtain rfl := opposite_corner y hy
    refine ⟨(lu, ru), (choices_iff _ _ _).mp hu, List.mem_map.mpr ?_⟩
    exact ⟨(rv, lv), (choices_iff _ _ _).mp hv, hs.symm⟩
  · rintro ⟨⟨lu, ru⟩, hu, hv⟩
    obtain ⟨⟨rv, lv⟩, hv, he⟩ := List.mem_map.mp hv
    exact ⟨some T, some T, some T, some T, some F, some F, lu, ru, rv, lv,
      rfl, rfl, rfl, (choices_iff _ _ _).mpr hu, (choices_iff _ _ _).mpr hv, he.symm⟩

/-- Every pair in the appropriate row occurs, and only the pairs in that row.
The finite case distinction is exhaustive because an attachment either has
degree one, has degree two, or is outside the domain of the construction. -/
theorem produces_iff (du dv : Nat) (s : Summary × Summary) :
    Produces du dv s ↔ s ∈ listed du dv := by
  rw [produces_outputs]
  have h : summary [T,F,T] = summary [T] := by decide
  match du, dv with
  | 1, 1 =>
    simp [outputs, choices, listed, strip, h, or_comm, or_left_comm]
  | 2, 1 | 1, 2 | 2, 2 => simp [outputs, choices, listed, strip, or_comm]
  | 0, _ | _, 0 | _+3, _ | _, _+3 => simp [outputs, choices, listed]

end ConvexOrthogonal.Lens

