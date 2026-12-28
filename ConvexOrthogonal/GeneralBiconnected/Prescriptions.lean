import ConvexOrthogonal.PlaneGraphs.Angular

/-!
# §5.3.2 and §5.3.3, `sec:oracle-angular`

Work with the entire incidence list of a vertex in G (or in a gadget).
An omitted inside sector and a retained prescribed sector are both
subtracted at the angular node. Only the latter produces a corner supply.
Zero flow on absent angular arcs is represented by the zero pair.
The pole case is handled separately by the all-prescribed lemma.
-/
namespace ConvexOrthogonal.Prescriptions
universe u
variable {D : Type u}

inductive Source where
  | free
  | prescribed (x : Option Letter)
  | omitted (x : Option Letter)
  deriving DecidableEq, Repr

namespace Source

def offset : Source → Int
  | .free => 0
  | .prescribed x | .omitted x => entryRot x

/-- No corner exists for an omitted sector. -/
def corner : Source → Option Int
  | .free => some 0
  | .prescribed x => some (entryRot x)
  | .omitted _ => none

def Allows (c : Source) (x : Option Letter) : Prop :=
  match c with
  | .free => True
  | .prescribed y | .omitted y => x = y

/-- Mask free corners, reject fixed nonzero rotations, leave omitted
sectors alone since they do not occur on the masked path. -/
def mask : Source → Option Source
  | .free | .prescribed none => some (.prescribed none)
  | .prescribed (some _) => none
  | .omitted x => some (.omitted x)

theorem mask_spec (c : Source) (x : Option Letter) :
    (∃ d, c.mask = some d ∧ d.Allows x) ↔
      c.Allows x ∧ (c.corner ≠ none → x = none) := by
  match c with
  | .free | .prescribed none | .prescribed (some _) | .omitted _ =>
    simp [mask, Allows, corner] <;> grind

/-- A mask on a free sector does not change vertex supplies. -/
theorem mask_offset {c d : Source} (h : c.mask = some d) : d.offset = c.offset := by
  match c with
  | .free | .prescribed none | .prescribed (some _) | .omitted _ =>
    simp [mask] at h <;> subst d <;> rfl

def send : Source → Option Letter → Angular
  | .free, x => Angular.encode x
  | _, _ => ⟨0, 0⟩

def Arc (c : Source) (deg : Nat) (f : Angular) : Prop :=
  f.Valid deg ∧ (c ≠ .free → f = ⟨0,0⟩)

/-- Canonical net flow accounts for every rotation that has not already
been prescribed. -/
theorem send_net {c : Source} {x : Option Letter} (h : c.Allows x) :
    entryRot x = c.offset + (c.send x).net := by
  cases c <;> simp [Allows, offset, send] at h ⊢ <;> subst x <;> simp [Angular.net]

theorem send_arc {c : Source} {x : Option Letter} {deg : Nat}
    (h : (Angular.encode x).Valid deg) : c.Arc deg (c.send x) := by
  cases c with
  | free => exact ⟨h, by simp⟩
  | prescribed _ | omitted _ => simp [Arc, send, Angular.Valid, Bit]

private theorem entry_injective {x y : Option Letter} (h : entryRot x = entryRot y) : x = y := by
  have inv (w : Option Letter) :
      Angular.decode ⟨entryRot w, 0⟩ = w := by
    match w with
    | none | some .T | some .F => rfl
  rw [← inv x, h, inv]

theorem Arc.allows {c : Source} {x : Option Letter} {f : Angular} {deg : Nat}
    (h : c.Arc deg f) (eq : entryRot x = c.offset + f.net) : c.Allows x := by
  cases c with
  | free => trivial
  | prescribed y | omitted y =>
    rw [h.2 (by simp)] at eq
    apply entry_injective
    simpa [offset, Angular.net] using eq

/-- At every retained corner the supply plus angular inflow is its rotation. -/
theorem corner_balance {c : Source} {x : Option Letter} {f : Angular} {b : Int}
    (hc : c.corner = some b) (eq : entryRot x = c.offset + f.net) :
    entryRot x = b + f.net := by
  cases c <;> simp [corner] at hc <;> subst b <;> exact eq

end Source

def supply (l : List D) (p : D → Source) : Int :=
  2 * (l.length : Int) - 4 - (l.map (Source.offset ∘ p)).sum

def Balanced (l : List D) (p : D → Source) (f : D → Angular) : Prop :=
  (∀ d ∈ l, (p d).Arc l.length (f d)) ∧ (l.map (Angular.net ∘ f)).sum = supply l p

def Realizes (l : List D) (p : D → Source) (f : D → Angular) (r : D → Option Letter) : Prop :=
  ∀ d ∈ l, entryRot (r d) = (p d).offset + (f d).net

variable {l : List D} {p : D → Source} {f : D → Angular} {r : D → Option Letter}

theorem rotation_sum (h : Realizes l p f r) :
    (l.map (entryRot ∘ r)).sum =
      (l.map (Source.offset ∘ p)).sum + (l.map (Angular.net ∘ f)).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, Function.comp_apply, List.sum_cons]
    omega

/-- The angular equations admit a flow for the specified rotations iff
the rotations obey the prescriptions and the sectors sum to four. -/
theorem angular_iff (deg : 2 ≤ l.length) :
    (∃ f, Balanced l p f ∧ Realizes l p f r) ↔
    SectorSum l r ∧ ∀ d ∈ l, (p d).Allows (r d) := by
  constructor
  · rintro ⟨f, ⟨arcs, flow⟩, eq⟩
    refine ⟨(sectorSum_iff l r).mpr ?_, fun d hd => (arcs d hd).allows (eq d hd)⟩
    rw [rotation_sum eq, flow, supply]
    omega
  · rintro ⟨angles, allowed⟩
    let f := fun d => (p d).send (r d)
    have eq : Realizes l p f r := fun d hd => Source.send_net (allowed d hd)
    have hc := Angular.complete deg angles
    refine ⟨f, ⟨fun d hd => Source.send_arc (hc.1 d hd), ?_⟩, eq⟩
    have := (sectorSum_iff l r).mp angles
    have := rotation_sum eq
    unfold supply
    omega

/-- When all sectors are prescribed (including the omitted outside
contribution at a pole), no angular supply or angular arcs remain. -/
theorem pole (angles : SectorSum l r) (allowed : ∀ d ∈ l, (p d).Allows (r d))
    (fixed : ∀ d ∈ l, p d ≠ .free) :
    supply l p = 0 ∧ Balanced l p (fun _ => ⟨0, 0⟩) := by
  have eq : l.map (Source.offset ∘ p) = l.map (entryRot ∘ r) := by
    apply List.map_congr_left
    intro d hd
    have h := Source.send_net (allowed d hd)
    have zero : (p d).send (r d) = ⟨0,0⟩ := by
      have ne := fixed d hd
      cases he : p d with
      | free => contradiction
      | prescribed _ | omitted _ => rfl
    simpa [zero, Angular.net] using h.symm
  have hs : supply l p = 0 := by
    rw [supply, eq, (sectorSum_iff _ _).mp angles]
    omega
  refine ⟨hs, fun d _ => by simp [Source.Arc, Angular.Valid, Bit], ?_⟩
  rw [hs]
  simp [Function.comp_def, Angular.net]
  generalize l = ls
  induction ls <;> simp_all

end ConvexOrthogonal.Prescriptions
