import ConvexOrthogonal.GeneralBiconnected.OracleConsistency

/-! §5.3. Collect the first recorded size for every named dart,
then check that every record agrees with this partial assignment.
The parent records and both records at each frozen key take part in
the same check. -/

namespace ConvexOrthogonal.Oracle
open Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting} {g : Dart E → Nat}
  {p : PoleSpec (Dart E)} {a : PortRecord p}

namespace Angles

def Profile (f : Dart E → Option Nat) (a : PortRecord p) :=
  (next a.order).map f = a.sectors.map some

instance (f : Dart E → Option Nat) (a : PortRecord p) : Decidable (Profile f a) := by
  unfold Profile
  infer_instance

theorem Profile.read {f : Dart E → Option Nat} (h : Profile f a) (ext : Extends f g) :
    a.sectors = (next a.order).map g := by
  let read := fun x : Option Nat => x.getD 0
  have e := congrArg (List.map read) (Eq.symm h)
  simp only [List.map_map,Function.comp_def,read,Option.getD_some] at e
  have he : a.sectors.map (fun x => x) = a.sectors := List.map_id _
  rw [he] at e
  apply e.trans
  apply List.map_congr_left
  intro d hd
  have val := List.mem_map_of_mem (f:=f) hd
  rw [h] at val
  obtain ⟨n,_,eq⟩ := List.mem_map.mp val
  rw [eq.symm,ext d n eq.symm]
  rfl

end Angles

namespace Layout
variable [DecidableEq E]

def answers (A : Layout D K E) (q : State u v) (s : A.Setting) (d : Dart E) :=
  [Angles.lookup q.portU d,Angles.lookup q.portV d] ++
    A.keys.flatMap (fun k => [Angles.lookup (s k).1 d,Angles.lookup (s k).2 d])

def firstAnswer (A : Layout D K E) (q : State u v) (s : A.Setting) (d : Dart E) :=
  (A.answers q s d).findSome? id

def Filled (A : Layout D K E) (q : State u v) (s : A.Setting) : Prop :=
  let f := A.firstAnswer q s
  Profile f q.portU ∧ Profile f q.portV ∧ ∀ k ∈ A.keys, Profile f (s k).1 ∧ Profile f (s k).2

instance (A : Layout D K E) (q : State u v) (s : A.Setting) :
    Decidable (A.Filled q s) := by
  unfold Filled
  infer_instance

theorem answers_iff (all : ∀ k, k ∈ A.keys) {d : Dart E} {n : Nat} :
    some n ∈ A.answers q s d ↔ Wiring.Names (A.update s A.prescription []) q d n := by
  simp only [answers,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_flatMap,
    all,true_and,eq_comm (a:=some n),Angles.lookup_iff]
  rw [or_assoc]
  rfl

theorem firstAnswer_name (all : ∀ k, k ∈ A.keys) {d : Dart E} {n : Nat}
    (h : A.firstAnswer q s d = some n) : Wiring.Names (A.update s A.prescription []) q d n := by
  obtain ⟨xs,a,ys,e,ha,_⟩ := List.findSome?_eq_some_iff.mp h
  apply (answers_iff all).mp
  change a = some n at ha
  rw [e,ha]
  simp

theorem name_not_none (all : ∀ k, k ∈ A.keys) {d : Dart E} {n : Nat}
    (h : Wiring.Names (A.update s A.prescription []) q d n) : A.firstAnswer q s d ≠ none := by
  intro no
  have impossible : some n = none := List.findSome?_eq_none_iff.mp no _ ((answers_iff all).mpr h)
  contradiction

theorem fill (all : ∀ k, k ∈ A.keys) (ext : Extends (A.firstAnswer q s) g)
    (read : a.sectors = (Angles.next a.order).map g)
    (names : ∀ d n, Before a d n → Wiring.Names (A.update s A.prescription []) q d n) :
    Profile (A.firstAnswer q s) a := by
  rw [Profile,read,List.map_map]
  apply List.map_congr_left
  intro d hd
  have hit := name_not_none all (names d _ ⟨g,read,(next_perm _).mem_iff.mp hd,rfl⟩)
  cases eq : A.firstAnswer q s d with
  | none => contradiction
  | some n => exact congrArg some (ext d n eq).symm

end Layout

namespace Wiring.Incidence
variable [DecidableEq E] (I : W.Incidence P G l r q) {h : CommonAngles G l r q g}
    (e : ∀ j k (eq : B.model j = .frozen k),
      s k = ((I.frozen j k eq).1.record h,(I.frozen j k eq).2.record h))

include e in
theorem agrees : Extends (A.firstAnswer q s) g :=
  fun _ _ z => I.angle e (Layout.firstAnswer_name I.used z)

include e in
theorem filled : A.Filled q s := by
  have ext := I.agrees e
  refine ⟨Layout.fill I.used ext h.portU (fun _ _ m => .inl m),
    Layout.fill I.used ext h.portV (fun _ _ m => .inr (.inl m)),?_⟩
  intro k _
  obtain ⟨a,b⟩ := I.records_at e k
  exact ⟨Layout.fill I.used ext a (fun _ _ m => .inr (.inr ⟨k,.inl m⟩)),
    Layout.fill I.used ext b (fun _ _ m => .inr (.inr ⟨k,.inr m⟩))⟩

end Wiring.Incidence
end ConvexOrthogonal.Oracle
