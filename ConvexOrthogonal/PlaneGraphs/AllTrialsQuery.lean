import ConvexOrthogonal.PlaneGraphs.AllTrialsLists

/-! §3.4 co:14. Undo the orientation of a trial on its finite output.
Its price is a field, so the scan compares integer headers, not tapes.
-/
namespace ConvexOrthogonal.Plane.Outer.Batch
open Report
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {E : Type} {G : Plane E}

abbrev Ticket (E : Type) := List (Dart E) × Output E

def price (x : Ticket E) : ℤ := x.2.price

def back (p : E → Bool) (x : Row E) : Row E :=
  if p x.edge then ⟨x.edge,x.last,x.first,bar x.bends⟩ else x

def revertRows (p : E → Bool) : List (Row E) → ℕ × List (Row E)
  | [] => (1,[])
  | r :: rs =>
    let t := revertRows p rs
    (8 + 6*r.bends.length + t.1,back p r :: t.2)

theorem rows_back (p : E → Bool) (s : Shape E) (es : List E) :
    (revertRows p (rows es s)).2 = rows es (s.switch p) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold rows at *
    cases h : p e <;> simp [revertRows,back,h,Shape.switch,Dart.switch,ih]

theorem rows_bound (p : E → Bool) (s : Shape E) (es : List E)
    (h : ∀ e ∈ es, (s.bends e).length ≤ 5) :
    (revertRows p (rows es s)).1 ≤ 1 + 38 * es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have one := h e List.mem_cons_self
    have t := ih fun i m => h i (List.mem_cons_of_mem _ m)
    unfold rows at *
    simp only [List.map_cons,revertRows,List.length_cons]
    omega

variable [DecidableEq E]

def undo (l : List (Dart E)) : Option (Output E) → ℕ × Option (Ticket E)
  | none => (1,none)
  | some x =>
    let t := revertRows (bits l) x.tape
    (4 + (mark l).1 + t.1,some (l,⟨t.2,x.price⟩))

def admissible (G : Plane E) (x : Ticket E) : Prop :=
  ∃ s, (G.atFace x.1).Convex s ∧ x.2 = describe G s

theorem describe_back (l : List (Dart E)) (s : Shape E) :
    (undo l (some (describe G s))).2 =
      some (l,describe G (s.switch (flipAt l))) := by
  have eq : G.cost (s.switch (flipAt l)) = G.cost s := switch_cost G _ s
  simp only [undo,describe,bits_eq,rows_back,eq]

theorem undo_ok {l : List (Dart E)} {v : ℝ} {out : Option (Output E)}
    (ok : Correct (G.trial l) true v out) :
    Answers (fun x => x.1 = l ∧ admissible G x) price (undo l out).2 ∧
    (undo l out).1 ≤ 5 + 2*l.length + 38*G.edges.length := by
  rcases ok with ⟨rfl,no⟩ | ⟨f,_,yes,rfl,_,best⟩
  · refine ⟨.none ?_,by simp [undo]; omega⟩
    rintro ⟨_,_⟩ ⟨rfl,s,valid,_⟩
    exact no ⟨s.switch (flipAt _),(switch_convex _ _ _ _).mpr valid⟩
  let s := (G.trial l).decode f
  change Answers _ price (undo l (some (describe G s))).2 ∧
    (undo l (some (describe G s))).1 ≤ _
  rw [describe_back]
  constructor
  · apply Answers.some
    · refine ⟨rfl,s.switch (flipAt l),?_,rfl⟩
      rw [← switch_convex _ (flipAt l),Shape.switch_twice]
      exact yes
    rintro ⟨a,o⟩ ⟨ha,r,hv,ho⟩
    change a = l at ha
    change o = describe G r at ho
    subst a o
    have t := best (r.switch (flipAt l)) ((switch_convex _ _ _ _).mpr hv)
    change (G.cost (s.switch (flipAt l)) : ℤ) ≤ G.cost r
    rw [show G.cost (s.switch (flipAt l)) = G.cost s from switch_cost G _ s]
    change G.cost s ≤ (G.trial l).cost (r.switch (flipAt l)) at t
    rw [trial,switch_cost] at t
    exact Int.ofNat_le.mpr t
  have fit (e) (m : e ∈ G.edges) : (s.bends e).length ≤ 5 := by
    refine le_trans (unsplit_fits (G.trial l) _ e m) ?_
    unfold slots
    split <;> decide
  have w := rows_bound (bits l) s G.edges fit
  simp only [undo,mark_count,describe]
  omega

variable (h : Source G) (a : G.Numbers) (S : External.Solver) (K : External.Rounder)

noncomputable def call (l : Face G) := run (domain h l) a true

noncomputable def test (l : Face G) :=
  undo l.1 ((call h a l).answer S K).2

def localWork (l : Face G) :=
  (build G l.1).1 + 5 + 2*l.1.length + 38*G.edges.length + 2*G.edges.length + 12

theorem local_bound (l : Face G) (h : Source G) :
    localWork l ≤ 230 * G.vertices.length := by
  have b := build_bound h l
  have n := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  have m := h.part.max_edges h.upper
  have f := (h.part.atFace l.2).walks.length_eq
  rw [List.flatten_cons,List.length_append,darts_length] at f
  change l.1.length + _ = 2*G.edges.length at f
  unfold localWork
  omega

theorem one (l : Face G) (opt : (call h a l).Optimal (build G l.1).2 true S K) :
    Answers (fun x => x.1 = l.1 ∧ admissible G x) price (test h a S K l).2 ∧
    (build G l.1).1 + (test h a S K l).1 + 2*G.edges.length + 12 ≤ localWork l := by
  have c : Correct (G.trial l.1) true ((call h a l).value S K) ((call h a l).answer S K).2 :=
    (build_eq G l.1) ▸ (show Correct (build G l.1).2 true ((call h a l).value S K)
      ((call h a l).answer S K).2 from opt)
  obtain ⟨ans,w⟩ := undo_ok c
  refine ⟨ans,?_⟩
  unfold test localWork
  omega

end ConvexOrthogonal.Plane.Outer.Batch
