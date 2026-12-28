import ConvexOrthogonal.GeneralBiconnected.Common
import ConvexOrthogonal.GeneralBiconnected.Prescriptions

/-! §§5.3–5.4. Simultaneous angular, cycle and path equations for a
fixed choice. Incidences are shared by all constraints. A slot on a row
is either attached to a vertex or has a constant supply (letter or flat).
The construction of these lists from a skeleton is a separate question. -/
namespace ConvexOrthogonal.Common
open Prescriptions
universe u
variable {D : Type u}
abbrev Slot (D : Type u) := Sum D (Option Letter)

def read (r : D → Option Letter) : Slot D → Option Letter := Sum.elim r id
def inflow (p : D → Source) (f : D → Angular) : Slot D → Int :=
  Sum.elim (fun d => (p d).offset + (f d).net) entryRot

def Rule.mask : Rule → Prop
  | .inactive => True
  | .path _ q => q.first = none
  | .cycle _ => False

/-- Zero angular capacities and the rejection check for fixed corners. -/
def disabled (p : D → Source) (f : D → Angular) : Slot D → Prop :=
  Sum.elim (fun d => (p d).offset = 0 ∧ f d = ⟨0,0⟩) (fun x => x = none)

structure Choice (D : Type u) where
  vertices : List (List D)
  paid : List (D × D)
  p : D → Source
  rows : List (Rule × List (Slot D))
  offset : Nat

namespace Choice
variable (G : Choice D)

/-- The only charged vertices are the virtual vertices of chain gadgets,
whose sectors are free or fixed flat. -/
structure Indexed : Prop where
  degree : ∀ l ∈ G.vertices, 2 ≤ l.length
  charged : ∀ z ∈ G.paid, [z.1,z.2] ∈ G.vertices ∧
    (G.p z.1).offset = 0 ∧ (G.p z.2).offset = 0
  corners : ∀ a ∈ G.rows, ∀ d, Sum.inl d ∈ a.2 →
    (G.p d).corner ≠ none ∧ ∃ l ∈ G.vertices, d ∈ l
  requests : ∀ a ∈ G.rows, a.1.Valid a.2.length

def Feasible (f : D → Angular) : Prop :=
  (∀ l ∈ G.vertices, Balanced l G.p f) ∧
  ∀ a ∈ G.rows, a.1.arcs (a.2.map (inflow G.p f)) ∧
    (a.1.mask → ∀ x ∈ a.2, disabled G.p f x)

def Valid (r : D → Option Letter) : Prop :=
  (∀ l ∈ G.vertices, SectorSum l r ∧ ∀ d ∈ l, (G.p d).Allows (r d)) ∧
  ∀ a ∈ G.rows, a.1.accepts (strip (a.2.map (read r)))

def cost (f : D → Angular) : Int :=
  G.offset + (G.paid.map (fun z => Angular.cost [z.1,z.2] f)).sum

def bends (r : D → Option Letter) : Int :=
  G.offset + (G.paid.map (fun z => virtualBends [z.1,z.2] r)).sum

def decode (f : D → Angular) (d : D) : Option Letter :=
  match G.p d with
  | .free => Angular.decode (f d)
  | .prescribed x | .omitted x => x

def encode (r : D → Option Letter) (d : D) : Angular := (G.p d).send (r d)

variable {G} {l : List D} {r : D → Option Letter} {f : D → Angular}

theorem realizes (h : Balanced l G.p f) : Realizes l G.p f (G.decode f) := by
  intro d hd
  obtain ⟨hv,off⟩ := h.1 d hd
  unfold decode
  cases e : G.p d with
  | free => simpa [Source.offset] using hv.entryRot_decode
  | prescribed x | omitted x =>
    rw [off (by simp [e])]
    simp [Source.offset,Angular.net]

private theorem row_eq (hg : G.Indexed) (h : ∀ l ∈ G.vertices, Realizes l G.p f r)
    {a} (ha : a ∈ G.rows) :
    a.2.map (inflow G.p f) = (a.2.map (read r)).map entryRot := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro (d|x) hx
  · obtain ⟨_,l,hl,hd⟩ := hg.corners a ha d hx
    exact (h l hl d hd).symm
  · rfl

private theorem cmpSum {A : Type u} (xs : List A) {x y : A → Int}
    (h : ∀ z ∈ xs, x z ≤ y z) : (xs.map x).sum ≤ (xs.map y).sum := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons z zs ih =>
    have := ih (fun a ha => h a (by simp [ha]))
    have := h z (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sound (hg : G.Indexed) (h : G.Feasible f) :
    G.Valid (G.decode f) ∧ G.bends (G.decode f) ≤ G.cost f := by
  have real := fun l hl => realizes (h.1 l hl)
  have ok := fun l hl => (angular_iff (hg.degree l hl)).mp ⟨f,h.1 l hl,real l hl⟩
  refine ⟨⟨ok,?_⟩,?_⟩
  · intro a ha
    have hh := (h.2 a ha).1
    rw [row_eq hg real ha] at hh
    exact (Rule.correct (by simpa using hg.requests a ha)).mp hh
  · apply Int.add_le_add_left
    apply cmpSum
    intro z hz
    obtain ⟨mem,e₁,e₂⟩ := hg.charged z hz
    rw [← Angular.cost_eq rfl (ok _ mem).1]
    unfold Angular.cost
    apply cmpSum
    intro d hd
    have he : (G.p d).offset = 0 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hv := ((h.1 _ mem).1 d hd).1
    have eq := real _ mem d hd
    rw [he,Int.zero_add] at eq
    have same : G.decode f d = Angular.decode (f d) := by
      have inj (x : Option Letter) : Angular.decode ⟨entryRot x,0⟩ = x := by
        match x with | none | some .T | some .F => rfl
      rw [← inj (G.decode f d), eq, ← hv.entryRot_decode, inj]
    simp only [Function.comp_apply, same]
    exact hv.cancel

private theorem flat_mask {c : Rule} {xs : Entries} (hm : c.mask)
    (h : c.accepts (strip xs)) : strip xs = [] := by
  cases c with
  | cycle => contradiction
  | inactive => exact h
  | path t q =>
    have hd : Dominates t (summary (strip xs)) q := h.2
    exact List.head?_eq_none_iff.mp
      (hd.2.elim id fun z => (z.1 hm).elim)

theorem complete (hg : G.Indexed) (h : G.Valid r) :
    G.Feasible (G.encode r) ∧ G.cost (G.encode r) = G.bends r := by
  have real : ∀ l ∈ G.vertices, Realizes l G.p (G.encode r) r :=
    fun l hl d hd => Source.send_net ((h.1 l hl).2 d hd)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l hl
    have hc := Angular.complete (hg.degree l hl) (h.1 l hl).1
    refine ⟨fun d hd => Source.send_arc (hc.1 d hd),?_⟩
    have := (sectorSum_iff l r).mp (h.1 l hl).1
    have := rotation_sum (real l hl)
    unfold supply
    omega
  · intro a ha
    rw [row_eq hg real ha]
    refine ⟨(Rule.correct (by simpa using hg.requests a ha)).mpr (h.2 a ha),?_⟩
    intro hm x hx
    have zero := (PathFlow.all_flat_iff _).mpr (flat_mask hm (h.2 a ha)) _
      (List.mem_map_of_mem hx)
    have flat : read r x = none := by
      cases he : read r x with
      | none => rfl
      | some b => rw [he] at zero; cases b <;> contradiction
    cases x with
    | inr y => exact flat
    | inl d =>
      change r d = none at flat
      obtain ⟨_,l,hl,hd⟩ := hg.corners a ha d hx
      have ha' := (h.1 l hl).2 d hd
      change (G.p d).offset = 0 ∧ G.encode r d = ⟨0,0⟩
      unfold encode
      cases e : G.p d <;> simp [e, Source.Allows, flat, Source.send, Source.offset,
        Angular.encode] at ha' ⊢ <;> simp [← ha',entryRot]
  · unfold cost bends
    apply congrArg (fun x : Int => (G.offset : Int) + x)
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    obtain ⟨mem,e₁,e₂⟩ := hg.charged z hz
    rw [← Angular.cost_eq rfl (h.1 _ mem).1]
    unfold Angular.cost
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    have he : (G.p d).offset = 0 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    have hm := real _ mem d hd
    rw [he, Int.zero_add] at hm
    simp only [Function.comp_apply]
    unfold encode at *
    cases hp : G.p d with
    | free => rfl
    | prescribed x | omitted x =>
      rw [hp] at hm
      cases hr : r d with
      | none => rfl
      | some x => rw [hr] at hm; cases x <;> simp [entryRot,Letter.val,Source.send,Angular.net] at hm

theorem budget (hg : G.Indexed) (b : Int) :
    (∃ f, G.Feasible f ∧ G.cost f ≤ b) ↔ ∃ r, G.Valid r ∧ G.bends r ≤ b := by
  constructor
  · rintro ⟨f,h,le⟩
    obtain ⟨ok,bd⟩ := sound hg h
    exact ⟨_,ok,Int.le_trans bd le⟩
  · rintro ⟨r,h,le⟩
    obtain ⟨ok,eq⟩ := complete hg h
    exact ⟨_,ok,eq ▸ le⟩

theorem optimum (hg : G.Indexed) (hf : G.Feasible f)
    (best : ∀ g, G.Feasible g → G.cost f ≤ G.cost g) :
    G.Valid (G.decode f) ∧ G.bends (G.decode f) = G.cost f ∧
    ∀ r, G.Valid r → G.cost f ≤ G.bends r := by
  obtain ⟨h,le⟩ := sound hg hf
  have lb : ∀ r, G.Valid r → G.cost f ≤ G.bends r := by
    intro r hr
    obtain ⟨ok,eq⟩ := complete hg hr
    rw [← eq]
    exact best _ ok
  exact ⟨h,Int.le_antisymm le (lb _ h),lb⟩

end Choice
end ConvexOrthogonal.Common
