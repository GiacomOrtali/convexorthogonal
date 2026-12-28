import ConvexOrthogonal.GeneralBiconnected.OraclePortChoice
import ConvexOrthogonal.GeneralBiconnected.OracleProduct

/-! §5.3, the finite scan over complete frozen records. For fixed
skeleton lists, pole incidence lists and frozen keys, read one choice
of both port records at every frozen component. This construction
does not use the incoming costs or any child table witnesses. -/

namespace ConvexOrthogonal.Oracle
open Angles
variable {J D K E : Type} {G : Plane E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

namespace Layout

abbrev Setting (A : Layout D K E) :=
  ∀ k, PortRecord (A.child k).u × PortRecord (A.child k).v

variable [DecidableEq K] [DecidableEq E]

def settings (A : Layout D K E) (all : ∀ k, k ∈ A.keys) : List A.Setting :=
  Product.all (fun k => (Enumeration.ports (A.child k).u) ×ˢ
    (Enumeration.ports (A.child k).v)) A.keys all

theorem mem_settings (s : A.Setting) (all : ∀ k, k ∈ A.keys) : s ∈ A.settings all := by
  rw [settings,Product.mem_all_iff]
  intro k
  exact List.mem_product.mpr ⟨Enumeration.mem_ports _ _,Enumeration.mem_ports _ _⟩

omit [DecidableEq K] [DecidableEq E] in
private theorem count_flat {X Y : Type} (xs : List X) {f : X → List Y} {n}
    (le : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (le _)

omit [DecidableEq K] in
theorem ports_bound (p : PoleSpec (Dart E)) : (Enumeration.ports p).length ≤ 4 ^ 8 := by
  unfold Enumeration.ports
  dsimp only
  split
  · rename_i h
    apply Nat.le_trans (count_flat _ fun a => count_flat _ fun b =>
      List.length_filterMap_le (Enumeration.makePort p a b) _)
    rw [Enumeration.strings_count,Enumeration.strings_count,Enumeration.strings_count]
    have hi := Nat.pow_le_pow_left (show p.inside.length ≤ 4 by omega) p.inside.length
    have ho := Nat.pow_le_pow_left (show p.outside.length ≤ 4 by omega) p.outside.length
    apply Nat.le_trans (Nat.mul_le_mul hi (Nat.mul_le_mul ho (Nat.le_refl _)))
    change 4 ^ _ * (4 ^ _ * 4 ^ _) ≤ _
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.zero_le _

theorem settings_bound (all : ∀ k, k ∈ A.keys) :
    (A.settings all).length ≤ (4 ^ 16) ^ A.keys.length := by
  rw [settings,Product.all,List.length_map]
  apply Product.size
  intro k
  rw [List.length_product]
  change _ ≤ 4 ^ 8 * 4 ^ 8
  exact Nat.mul_le_mul (ports_bound _) (ports_bound _)

end Layout

namespace Wiring
variable {P : Pieces B A}

structure Frames (P : Pieces B A) (i : Item E) (q : State u v) : Prop where
  frozen : ∀ j k, B.model j = .frozen k →
    Frame i q (P j).branch.U (A.child k).u ∧ Frame i q (P j).branch.V (A.child k).v
  chain : ∀ j x, B.model j = .chain x →
    Frame i q (P j).branch.U x.u ∧ Frame i q (P j).branch.V x.v
  lens : ∀ j x, B.model j = .lens x →
    Frame i q (P j).branch.U x.u ∧ Frame i q (P j).branch.V x.v

def Selected (P : Pieces B A) (i : Item E) (s : A.Setting) : Prop :=
  ∀ j k, B.model j = .frozen k →
    Read i (P j).branch.U (s k).1 ∧ Read i (P j).branch.V (s k).2

/-- Only the key inventory is used for the bijection between the
array of frozen records and its occurrences in the skeleton. -/
theorem Frames.select (frames : Frames P i q) (ports : Ports q i)
    (fu : Fresh i u) (fv : Fresh i v) (all : ∀ j, j ∈ B.keys)
    (keys : (B.keys.flatMap (fun j => (B.model j).key)).Perm A.keys)
    (nd : A.keys.Nodup) (used : ∀ k, k ∈ A.keys) :
    ∃ s : A.Setting, Selected P i s := by
  have one (k) : ∃ j, B.model j = .frozen k := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (keys.mem_iff.mpr (used k))
    refine ⟨j,?_⟩
    cases e : B.model j <;> simp [e,Component.key] at hj ⊢
    exact hj.symm
  obtain ⟨owner,ho⟩ := Classical.axiomOfChoice one
  have read (k) : ∃ a : PortRecord (A.child k).u × PortRecord (A.child k).v,
      Read i (P (owner k)).branch.U a.1 ∧ Read i (P (owner k)).branch.V a.2 := by
    obtain ⟨a,ha⟩ := (frames.frozen _ _ (ho k)).1.read ports fu fv
    obtain ⟨b,hb⟩ := (frames.frozen _ _ (ho k)).2.read ports fu fv
    exact ⟨(a,b),ha,hb⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice read
  refine ⟨s,?_⟩
  intro j k e
  have eq : j = owner k := Bundle.unique_cell (d:=k) (keys.symm.nodup nd) (all j) (all _)
    (by simp [e,Component.key]) (by simp [ho,Component.key])
  subst j
  exact hs k

theorem Frames.enumerated [DecidableEq K] [DecidableEq E] (frames : Frames P i q)
    (ports : Ports q i) (fu : Fresh i u) (fv : Fresh i v)
    (idx : B.Indexed A q) (rows : A.Indexed q) :
    ∃ s ∈ A.settings rows.all, Selected P i s := by
  obtain ⟨s,h⟩ := frames.select ports fu fv idx.all idx.frozen rows.keys rows.all
  exact ⟨s,Layout.mem_settings s rows.all,h⟩

end Wiring
end ConvexOrthogonal.Oracle
