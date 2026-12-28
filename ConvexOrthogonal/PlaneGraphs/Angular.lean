import ConvexOrthogonal.PlaneGraphs.Trace

/-!
# Angular arcs (§§3.2 and 3.3, `de:11` and `le:12`)

An incidence is named by a dart of an arbitrary type D. A local list
enumerates the incidences at a vertex. Counts and costs use multiplicities.
The same encoding and decoding functions act on the whole incidence set.
-/

namespace ConvexOrthogonal

universe u
variable {D : Type u}

/-- In units of a right angle. At degree at least two a sector has size
one, two or three. -/
def sectorSize (x : Option Letter) : Int := 2 - entryRot x

theorem sectorSize_bounds (x : Option Letter) : 1 ≤ sectorSize x ∧ sectorSize x ≤ 3 := by
  match x with
  | none | some .T | some .F => decide

def SectorSum (l : List D) (r : D → Option Letter) : Prop :=
  (l.map (sectorSize ∘ r)).sum = 4

theorem sectorSum_iff (l : List D) (r : D → Option Letter) :
    SectorSum l r ↔ (l.map (entryRot ∘ r)).sum = 2 * (l.length : Int) - 4 := by
  have identity : (l.map (sectorSize ∘ r)).sum + (l.map (entryRot ∘ r)).sum =
      2 * (l.length : Int) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, sectorSize,
        List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
  unfold SectorSum
  omega

private theorem size_lower (l : List D) (r : D → Option Letter) :
    (l.length : Int) ≤ (l.map (sectorSize ∘ r)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := (sectorSize_bounds (r x)).1
    simp only [List.map_cons, Function.comp_apply, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

theorem SectorSum.reflex_degree {l : List D} {r : D → Option Letter}
    (h : SectorSum l r) (deg : 2 ≤ l.length)
    {x : D} (hx : x ∈ l) (hr : r x = some .F) : l.length = 2 := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hx
  have hs := size_lower s r
  have ht := size_lower t r
  have hsx : sectorSize (r x) = 3 := by rw [hr]; rfl
  simp only [SectorSum, List.map_append, List.map_cons, Function.comp_apply, hsx,
    List.sum_append, List.sum_cons, List.length_append, List.length_cons] at h deg ⊢
  omega

/-- The cost of the bend retained after suppressing a degree-two
virtual vertex. Flat vertices contribute zero. -/
def virtualBends (l : List D) (r : D → Option Letter) : Int :=
  if l.all (fun d => (r d).isNone) then 0 else 1

/-- Angular flow pair for one incidence (`de:11`). -/
structure Angular where
  forward : Int
  reverse : Int
  deriving DecidableEq, Repr

namespace Angular

def net (f : Angular) : Int := f.forward - f.reverse

/-- An absent reverse arc is represented by a forced zero. -/
def Valid (deg : Nat) (f : Angular) : Prop :=
  Bit f.forward ∧ Bit f.reverse ∧ (deg ≠ 2 → f.reverse = 0)

def Balanced (l : List D) (f : D → Angular) : Prop :=
  (∀ d ∈ l, Valid l.length (f d)) ∧
  (l.map (net ∘ f)).sum = 2 * (l.length : Int) - 4

def decode (f : Angular) : Option Letter :=
  if f.net = 1 then some .T else if f.net = -1 then some .F else none

def encode : Option Letter → Angular
  | none => ⟨0, 0⟩
  | some .T => ⟨1, 0⟩
  | some .F => ⟨0, 1⟩

@[simp] theorem decode_encode (x : Option Letter) : decode (encode x) = x := by
  match x with
  | none | some .T | some .F => rfl

@[simp] theorem net_encode (x : Option Letter) : net (encode x) = entryRot x := by
  match x with
  | none | some .T | some .F => rfl

theorem Valid.entryRot_decode {deg : Nat} {f : Angular} (h : Valid deg f) :
    entryRot (decode f) = net f := by
  simp only [Valid, Bit] at h
  unfold decode net
  split
  · exact Eq.symm (by assumption)
  split
  · exact Eq.symm (by assumption)
  change 0 = _
  omega

/-- Angular node conservation implies the sector-size equation. -/
theorem sound {l : List D} {f : D → Angular} (h : Balanced l f) :
    SectorSum l (decode ∘ f) := by
  rw [sectorSum_iff]
  have hmap : l.map (entryRot ∘ (decode ∘ f)) = l.map (net ∘ f) :=
    List.map_congr_left (fun d hd => (h.1 d hd).entryRot_decode)
  rw [hmap]
  exact h.2

/-- Canonical angular flow from any legal sector assignment. -/
theorem complete {l : List D} {r : D → Option Letter}
    (deg : 2 ≤ l.length) (h : SectorSum l r) : Balanced l (encode ∘ r) := by
  constructor
  · intro d hd
    change Valid l.length (encode (r d))
    cases hr : r d with
    | none => simp [Valid, encode, Bit]
    | some x =>
      cases x with
      | T => simp [Valid, encode, Bit]
      | F =>
        have hdeg := h.reflex_degree deg hd hr
        simp [Valid, encode, Bit, hdeg]
  · have hmap : l.map (net ∘ (encode ∘ r)) = l.map (entryRot ∘ r) :=
      List.map_congr_left (fun d _ => net_encode (r d))
    rw [hmap]
    exact (sectorSum_iff l r).mp h

/-- Reverse arcs are charged only at virtual vertices. -/
def cost (l : List D) (f : D → Angular) : Int := (l.map (reverse ∘ f)).sum

/-- Cancellation never increases a reverse flow, including at a flat
corner with equal nonzero angular flows. -/
theorem Valid.cancel {deg : Nat} {f : Angular} (h : Valid deg f) :
    (encode (decode f)).reverse ≤ f.reverse := by
  simp only [Valid, Bit] at h
  unfold decode net
  split
  · exact h.2.1.1
  split
  · change 1 ≤ _
    omega
  · exact h.2.1.1

theorem cancel_cost {l : List D} {f : D → Angular} (h : Balanced l f) :
    cost l (encode ∘ (decode ∘ f)) ≤ cost l f := by
  have valid := h.1
  clear h
  generalize l.length = deg at valid
  induction l with
  | nil => exact Int.le_refl _
  | cons d l ih =>
    have hd := (valid d (by simp)).cancel
    have ht := ih (fun x hx => valid x (by simp [hx]))
    simp only [cost, List.map_cons, List.sum_cons, Function.comp_apply] at ht ⊢
    omega

/-- Exactly one reverse unit for the two opposite turns, none for a
pair of flats. This is the virtual vertex part of `le:12`. -/
theorem cost_eq {l : List D} {r : D → Option Letter}
    (deg : l.length = 2) (h : SectorSum l r) :
    cost l (encode ∘ r) = virtualBends l r := by
  match l with
  | [x, y] =>
    have shape (d : D) : r d = none ∨ r d = some .T ∨ r d = some .F := by
      match r d with
      | none | some .T | some .F => decide
    rcases shape x with hx | hx | hx <;> rcases shape y with hy | hy | hy <;>
      simp [cost, SectorSum, virtualBends, hx, hy, sectorSize, entryRot, Letter.val, encode] at h ⊢
  | [] | [_] | _ :: _ :: _ :: _ => simp at deg

theorem cost_bound {l : List D} {f : D → Angular}
    (deg : l.length = 2) (h : Balanced l f) :
    virtualBends l (decode ∘ f) ≤ cost l f := by
  rw [← cost_eq deg (sound h)]
  exact cancel_cost h

end Angular
end ConvexOrthogonal
