import ConvexOrthogonal.GeneralBiconnected.Choice

/-! §5.3.2, sec:oracle-boundary. A cut has one incoming and one
outgoing boundary bit. The memory variable across the cut has capacity
zero. Masked angular arcs have zero capacity, and fixed non-flat
entries at masked positions are rejected before solving. -/
namespace ConvexOrthogonal.Common
open PathArcs
variable {D : Type}

namespace Rule
def ty : Rule → PathType
  | .cycle t | .path t _ => t
  | .inactive => .I

instance (r : Rule) : Decidable r.mask := by
  cases r <;> unfold mask <;> infer_instance

def cut : Rule → Bool
  | .cycle _ => false
  | _ => true

def start : Rule → Int
  | .path t q => if q.first = none then 0 else PathFlow.initial t q
  | _ => 0

def finish : Rule → Int
  | .path t q => if q.first = none then 0 else PathFlow.terminal t q
  | _ => 0

def total : Rule → Int
  | .cycle _ => 4
  | .path t q => if q.first = none then 0
    else t.signed q.r + PathFlow.initial t q - PathFlow.terminal t q
  | .inactive => 0

def endpoints (r : Rule) (a b : Int) : Prop :=
  if r.cut then a = r.start ∧ b = r.finish else a = b

def equations (r : Rule) (ρ : List Int) : Prop :=
  ∃ a b, r.endpoints a b ∧ Row r.ty 2 ρ a b r.total

theorem bit_start (r : Rule) : Bit r.start := by
  cases r with
  | path t q => simp only [start]; split; exact (show Bit 0 from ⟨Int.le_refl _,by decide⟩); exact PathFlow.initial_bit _ _
  | _ => exact (show Bit 0 from ⟨Int.le_refl _,by decide⟩)

theorem bit_finish (r : Rule) : Bit r.finish := by
  cases r with
  | path t q => simp only [finish]; split; exact (show Bit 0 from ⟨Int.le_refl _,by decide⟩); exact PathFlow.terminal_bit _ _
  | _ => exact (show Bit 0 from ⟨Int.le_refl _,by decide⟩)

theorem uncut {r : Rule} (h : r.cut = false) : r.start = 0 ∧ r.finish = 0 := by
  cases r <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem empty {r : Rule} (h : r.Valid 0) : r.start = r.finish := by
  cases r with
  | path t q => exact (Nat.lt_irrefl _ h.1).elim
  | _ => rfl

theorem split_arcs (r : Rule) (ρ : List Int) :
    r.arcs ρ ↔ r.equations ρ ∧ (r.mask → ∀ e ∈ ρ, e = 0) := by
  cases r with
  | cycle t => simp [arcs,equations,endpoints,cut,ty,total,mask]
  | inactive => simp [arcs,equations,endpoints,cut,ty,total,mask,start,finish,and_comm] <;> grind
  | path t q =>
    by_cases h : q.first = none <;>
      simp [arcs,equations,endpoints,cut,ty,total,mask,start,finish,h,and_comm] <;> grind

end Rule

def base (p : D → Prescriptions.Source) : Slot D → Int :=
  Sum.elim (fun d => (p d).offset) entryRot

def angle (f : D → Angular) : Slot D → Angular := Sum.elim f (fun _ => ⟨0,0⟩)

def source (p : D → Prescriptions.Source) : Slot D → Prescriptions.Source :=
  Sum.elim p Prescriptions.Source.prescribed

theorem inflow_eq (p : D → Prescriptions.Source) (f : D → Angular) (x : Slot D) :
    inflow p f x = base p x + (angle f x).net := by
  cases x with
  | inl => rfl
  | inr e => exact (Int.add_zero (entryRot e)).symm

theorem disabled_iff (p : D → Prescriptions.Source) (f : D → Angular) (x : Slot D) :
    disabled p f x ↔ base p x = 0 ∧ angle f x = ⟨0,0⟩ := by
  match x with
  | .inl _ => rfl
  | .inr none => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  | .inr (some t) => cases t <;> exact ⟨fun h => by contradiction,fun h => by cases h.1⟩

namespace Choice

def Clean (G : Choice D) := ∀ a ∈ G.rows, a.1.mask → ∀ x ∈ a.2, base G.p x = 0

instance (G : Choice D) : Decidable G.Clean := by unfold Clean; infer_instance

theorem split_feasible (G : Choice D) (f : D → Angular) :
    G.Feasible f ↔ G.Clean ∧ (∀ l ∈ G.vertices, Prescriptions.Balanced l G.p f) ∧
      ∀ a ∈ G.rows, a.1.equations (a.2.map (inflow G.p f)) ∧
        (a.1.mask → ∀ x ∈ a.2, angle f x = ⟨0,0⟩) := by
  constructor
  · intro h
    exact ⟨fun a ha hm x hx => ((disabled_iff ..).mp ((h.2 _ ha).2 hm x hx)).1,h.1,
      fun a ha => ⟨((Rule.split_arcs ..).mp (h.2 _ ha).1).1,
      fun hm x hx => ((disabled_iff ..).mp ((h.2 _ ha).2 hm x hx)).2⟩⟩
  · rintro ⟨hc,hv,hq⟩
    refine ⟨hv,fun a ha => ⟨(Rule.split_arcs ..).mpr ⟨(hq _ ha).1,?_⟩,?_⟩⟩
    · intro hm e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      rw [inflow_eq,hc _ ha hm _ hx,(hq _ ha).2 hm _ hx]
      rfl
    · exact fun hm x hx => (disabled_iff ..).mpr ⟨hc _ ha hm _ hx,(hq _ ha).2 hm _ hx⟩

end Choice
end ConvexOrthogonal.Common
