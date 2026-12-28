import ConvexOrthogonal.GeneralBiconnected.OraclePattern

/-! §5.3, the order tests at ordinary vertices. An unfrozen lens may
have different first darts in different realized child rotations.
The two possible darts share a prescribed value whenever a common
record fixes the corner in a four-dart row. Use a common prescription
only if every possible entering dart names it. Frozen blocks and all
omitted inside angles are read from the selected records themselves. -/
namespace ConvexOrthogonal.Oracle
open Prescriptions Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting}

namespace Component

def entrances (A : Layout D K E) (s : A.Setting) : Component D K E → Bank → List (Dart E)
  | .frozen k,.left => (s k).2.block.take 1
  | .frozen k,.right => (s k).1.block.take 1
  | .chain x,.left => x.v.inside
  | .chain x,.right => x.u.inside
  | .lens x,.left => x.v.inside
  | .lens x,.right => x.u.inside

def tailKeys (A : Layout D K E) (s : A.Setting) : Component D K E → Bank → List (Dart E)
  | .frozen k,.left => (s k).2.block.drop 1
  | .frozen k,.right => (s k).1.block.drop 1
  | _,_ => []

end Component

namespace Wiring

theorem Incidence.entrance (I : W.Incidence P G l r q) (ok : I.Consistent s)
    (x : J × Bank) :
    (Pieces.route P x).start ∈ (B.model x.1).entrances A s x.2 := by
  obtain ⟨_,_,e⟩ := ok
  rcases x with ⟨j,b⟩
  change (Pieces.route P (j,b)).start ∈ (B.model j).entrances A s b
  have u := (P j).branch.startU
  have v := (P j).branch.startV
  cases eq : B.model j with
  | frozen k =>
    cases b <;> rw [Component.entrances,e j k eq]
    · change (P j).branch.left.start ∈ (P j).branch.V.darts.take 1
      rw [← v]; exact List.mem_cons_self
    · change (P j).branch.right.start ∈ (P j).branch.U.darts.take 1
      rw [← u]; exact List.mem_cons_self
  | chain t =>
    obtain ⟨a,c⟩ := I.chain j t eq
    cases b
    · exact c.block.mem_iff.mp (by change (P j).branch.left.start ∈ _; rw [← v]; exact List.mem_cons_self)
    · exact a.block.mem_iff.mp (by change (P j).branch.right.start ∈ _; rw [← u]; exact List.mem_cons_self)
  | lens t =>
    obtain ⟨a,c⟩ := I.lens j t eq
    cases b
    · exact c.block.mem_iff.mp (by change (P j).branch.left.start ∈ _; rw [← v]; exact List.mem_cons_self)
    · exact a.block.mem_iff.mp (by change (P j).branch.right.start ∈ _; rw [← u]; exact List.mem_cons_self)

def tailsFrom (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) :=
  xs.flatMap fun x => (B.model x.1).tailKeys A s x.2

theorem Incidence.tailsFrom_eq (I : W.Incidence P G l r q) (ok : I.Consistent s)
    (xs : List (J × Bank)) : tailsFrom B A s xs = tails P xs := by
  obtain ⟨_,_,e⟩ := ok
  unfold tailsFrom tails
  apply congrArg (fun f => xs.flatMap f)
  funext ⟨j,b⟩
  dsimp only
  generalize he : (Component.pole (P j).branch b).tail = ds
  cases eq : B.model j with
  | frozen k =>
    rw [← he]
    cases b <;> rw [Component.tailKeys,e j k eq] <;> rfl
  | chain | lens => cases b <;> rfl

variable [DecidableEq D]

def hiddenFrom (W : Wiring B A) (s : A.Setting) (d : D) : Option (Dart E) :=
  if (A.prescription d).corner.isSome then none else
    match A.vertices.find? (fun t => t.contains d) with
    | none => none
    | some ds =>
      match W.atVertex ds with
      | none => none
      | some xs => (tailsFrom B A s xs)[(omitted A ds).idxOf d]?

theorem Incidence.hiddenFrom_eq (I : W.Incidence P G l r q) (ok : I.Consistent s) :
    W.hiddenFrom s = W.hidden P := by
  funext d
  simp only [hiddenFrom,hidden,I.tailsFrom_eq ok]
  split <;> rfl

end Wiring

namespace Layout
variable [DecidableEq E]

def sharedSource (A : Layout D K E) (q : State u v) (xs : List (Dart E)) : Source :=
  match [some .T,none,some .F].find? (fun t => xs.all fun d => A.named q d t) with
  | none => .free
  | some t => .prescribed t

theorem sharedSource_spec (A : Layout D K E) (q : State u v) (xs : List (Dart E)) :
    A.sharedSource q xs = .free ∨ ∃ t, A.sharedSource q xs = .prescribed t ∧
      ∀ d ∈ xs, Wiring.Names A q d (sectorSize t).toNat := by
  unfold sharedSource
  split
  · exact .inl rfl
  · rename_i t h
    have hit := List.find?_some h
    change xs.all (fun d => A.named q d t) = true at hit
    exact .inr ⟨t,rfl,fun _ m => named_sound (List.all_eq_true.mp hit _ m)⟩

theorem sharedSource_free (all : ∀ k, k ∈ A.keys) (xs : List (Dart E)) :
    A.sharedSource q xs = .free ↔
      ∀ t, ¬ (∀ d ∈ xs, Wiring.Names A q d (sectorSize t).toNat) := by
  constructor
  · intro h t ht
    unfold sharedSource at h
    split at h
    · rename_i no
      have m : t ∈ [some .T,none,some .F] := by
        match t with | none | some .T | some .F => decide
      exact List.find?_eq_none.mp no _ m (List.all_eq_true.mpr (fun _ hm => named_complete all (ht _ hm)))
    · contradiction
  · intro h
    rcases A.sharedSource_spec q xs with free | ⟨_,_,fixed⟩
    · exact free
    exact (h _ fixed).elim

end Layout
end ConvexOrthogonal.Oracle
