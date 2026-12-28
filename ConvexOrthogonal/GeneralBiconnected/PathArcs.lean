import ConvexOrthogonal.PlaneGraphs.Arcs
import ConvexOrthogonal.GeneralBiconnected.PathFlow
import ConvexOrthogonal.GeneralBiconnected.ChainDominance

/-!
# §5.3.2–§5.3.3, indexed path constraints and the three-cap test

Unlike a cycle, a path does not identify its first and last memory
bits. They are separate boundary adjustments even at one corner.
A mask acts on the net rotations. At free corners it is achieved by
zero capacities on both angular arcs and at prescribed corners by
rejecting every non-flat angle.
-/
namespace ConvexOrthogonal.PathArcs

/-- Zero-based corner equations with an arbitrary integral radial capacity. -/
def Row (t : PathType) (cap : Int) (ρ : List Int) (a b total : Int) : Prop :=
  ∃ p z : Nat → Int, p 0 = a ∧ p ρ.length = b ∧ FaceArcs.radial ρ.length z = total ∧
    Bit (p 0) ∧ ∀ i (hi : i < ρ.length),
      Bit (p (i+1)) ∧ 0 ≤ z i ∧ z i ≤ cap ∧ t.signed ρ[i] + p i = p (i+1) + z i

private def push (x : Int) (p : Nat → Int) : Nat → Int
  | 0 => x
  | i+1 => p i

private theorem radial_cons (n : Nat) (z : Nat → Int) :
    FaceArcs.radial (n+1) z = z 0 + FaceArcs.radial n (fun i => z (i+1)) := by
  unfold FaceArcs.radial
  rw [List.ofFn_succ, List.sum_cons]
  rfl

variable {t : PathType} {cap a b total : Int} {xs : Entries} {q : Summary}

theorem row_iff_trace :
    Row t cap (xs.map entryRot) a b total ↔ Trace t cap xs a b total := by
  constructor
  · intro h
    induction xs generalizing a b total with
    | nil =>
      obtain ⟨p, z, rfl, rfl, rfl, ha, _⟩ := h
      exact .nil ha
    | cons x xs ih =>
      obtain ⟨p, z, rfl, rfl, rfl, ha, step⟩ := h
      obtain ⟨hm, hd, hc, eq⟩ := step 0 (by simp)
      rw [List.map_cons, List.length_cons, radial_cons]
      refine .cons ha hd hc eq (ih ?_)
      exact ⟨fun i => p (i+1), fun i => z (i+1), rfl, rfl, rfl, hm,
        fun i hi => step (i+1) (Nat.succ_lt_succ hi)⟩
  · intro h
    induction h with
    | nil ha => exact ⟨fun _ => _, fun _ => 0, rfl, rfl, rfl, ha, by simp⟩
    | @cons x xs a m b d s ha hd hc eq _ ih =>
      obtain ⟨p, z, h0, hb, hz, hp, step⟩ := ih
      refine ⟨push a p, push d z, rfl, hb, ?_, ha, ?_⟩
      · rw [List.map_cons, List.length_cons, radial_cons, ← hz]
        rfl
      · intro i hi
        cases i with
        | zero => exact ⟨hp, hd, hc, by rw [← h0] at eq; exact eq⟩
        | succ i => exact step i (Nat.lt_of_succ_lt_succ hi)

/-- The mask on a free corner has two arcs of capacity zero. -/
def MaskAngular (x : Option Letter) : Prop :=
  ∃ f : Angular, 0 ≤ f.forward ∧ f.forward ≤ 0 ∧ 0 ≤ f.reverse ∧ f.reverse ≤ 0 ∧
    f.net = entryRot x

theorem mask_angular (x : Option Letter) : MaskAngular x ↔ entryRot x = 0 := by
  constructor
  · rintro ⟨f, h₁, h₂, h₃, h₄, eq⟩
    unfold Angular.net at eq
    omega
  · intro h
    exact ⟨⟨0, 0⟩, by decide, by decide, by decide, by decide, h.symm⟩

/-- For an empty request the first conjunct describes the result of the
angular mask or the rejection test for a fixed corner. -/
def Network (t : PathType) (q : Summary) (xs : Entries) : Prop :=
  if q.first = none then
    (∀ x ∈ xs, entryRot x = 0) ∧ Row t 2 (xs.map entryRot) 0 0 0
  else
    Row t 2 (xs.map entryRot) (PathFlow.initial t q) (PathFlow.terminal t q)
      (t.signed q.r + PathFlow.initial t q - PathFlow.terminal t q)

/-- `le:terminal-requirements`, with indexed flows, including the masked
case from the preceding paragraph. -/
theorem network_iff (hx : xs ≠ []) (hr : Realizable t q) :
    Network t q xs ↔ Admissible t (strip xs) ∧ Dominates t (summary (strip xs)) q := by
  unfold Network
  split
  next he =>
    rw [row_iff_trace]
    change PathFlow.Masked t xs ↔ _
    rw [PathFlow.masked_iff]
    obtain ⟨w, _, rfl⟩ := hr
    have hw : w = [] := List.head?_eq_none_iff.mp he
    rw [hw]
    constructor
    · intro h
      rw [h]
      exact ⟨by simp [Admissible, NoPair, pairs, caps], Dominates.refl _ _⟩
    · exact fun h => h.2.of_old_empty rfl
  next he =>
    rw [row_iff_trace]
    exact PathFlow.le_terminal_requirements hx he hr

/-- Explicit three-cap version. The query restriction is on the prescribed
summary, not the output. -/
theorem three_cap_test (hx : xs ≠ []) (hr : Realizable t q)
    (hq : t = .O → ∃ w, Admissible .O w ∧ summary w = q ∧ caps w ≤ 3) :
    Network t q xs ↔ Chain.Bounded 3 t (strip xs) ∧ Dominates t (summary (strip xs)) q := by
  rw [network_iff hx hr]
  constructor
  · rintro ⟨ha, hd⟩
    refine ⟨⟨ha, ?_⟩, hd⟩
    rintro rfl
    obtain ⟨w, hw, rfl, le⟩ := hq rfl
    exact Nat.le_trans (Compatibility.caps_mono ha.1 hw.1 hd) le
  · exact fun h => ⟨h.1.1, h.2⟩

end ConvexOrthogonal.PathArcs

namespace ConvexOrthogonal.Chain
open PathArcs
variable {D : Type} {u v : PoleSpec D} {q : State u v}

/-- §5.1–§5.3. Apply the two indexed path tests to the same sequence of
degree-two vertices, on opposite sides. The computed cost is precisely
the dominance-table entry. This is a local statement about a chain, not
an assumption that a whole R-skeleton can realize the selected state. -/
theorem dominance_network (hu : u.inside.length = 1) (hv : v.inside.length = 1)
    (hq : q.ThreeCapState) (n b : Nat) :
    Table.Below (State.dominanceTable (entry 4 n) q) b ↔
      ∃ g : Entries, g.length = 6 ∧ Network q.kind.left q.L g ∧
        Network q.kind.right q.R (Gadget.opposite g) ∧ Gadget.charge n g ≤ b := by
  have nonempty (g : Entries) (h : g.length = 6) :
      g ≠ [] ∧ Gadget.opposite g ≠ [] := by
    have hg : (Gadget.opposite g).length = 6 := by simp [Gadget.opposite, h]
    exact ⟨List.ne_nil_of_length_pos (by omega), List.ne_nil_of_length_pos (by omega)⟩
  rw [dominance_gadget hu hv hq]
  constructor
  · rintro ⟨s, g, ⟨_, _, kind, dl, dr⟩, hg, ⟨hl, hr, sl, sr⟩, le⟩
    obtain ⟨hn, ho⟩ := nonempty g hg
    rw [kind] at hl hr dl dr
    rw [← sl] at dl
    rw [← sr] at dr
    refine ⟨g, hg, (three_cap_test hn q.realL hq.1).mpr ⟨hl, dl⟩,
      (three_cap_test ho q.realR hq.2).mpr ?_, le⟩
    rw [Gadget.opposite_word]
    exact ⟨hr, dr⟩
  · rintro ⟨g, hg, l, r, le⟩
    obtain ⟨hn, ho⟩ := nonempty g hg
    obtain ⟨hl, dl⟩ := (three_cap_test hn q.realL hq.1).mp l
    obtain ⟨hr, dr⟩ := (three_cap_test ho q.realR hq.2).mp r
    rw [Gadget.opposite_word] at hr dr
    let s : State u v := {
      portU := q.portU, portV := q.portV, kind := q.kind
      L := summary (strip g), R := summary (bar (strip g))
      realL := ⟨_, hl.1, rfl⟩
      realR := ⟨_, hr.1, rfl⟩
      balance := by rw [dl.1, dr.1]; exact q.balance
    }
    exact ⟨s, g, ⟨rfl, rfl, rfl, dl, dr⟩, hg, ⟨hl, hr, rfl, rfl⟩, le⟩

end ConvexOrthogonal.Chain
