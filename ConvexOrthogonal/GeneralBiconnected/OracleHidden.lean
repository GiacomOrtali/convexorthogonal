import ConvexOrthogonal.GeneralBiconnected.OraclePaidRows
import ConvexOrthogonal.GeneralBiconnected.OracleStatic

/-! §5.3, the omitted sectors inside frozen children. Replace the
omitted sector sizes by their readings from the selected records. Every
retained sector is left untouched, so this operation has no effect on
row indexing and preserves the two corners of each paid position. -/

namespace ConvexOrthogonal.Oracle
open Prescriptions Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting} {g : Dart E → Nat}

namespace Layout
variable [DecidableEq E]

/-- At each named omitted position the input dart is the next one
in counterclockwise order. No slot is inserted into an oracle row. -/
def hide (A : Layout D K E) (q : State u v) (hidden : D → Option (Dart E)) (d : D) : Source :=
  match A.prescription d, hidden d with
  | .omitted t, some e =>
    match A.source q e with
    | .prescribed x => .omitted x
    | _ => .omitted t
  | src, _ => src

variable (hidden : D → Option (Dart E))

theorem hide_corner (A : Layout D K E) (q : State u v) (d : D) :
    (A.hide q hidden d).corner = (A.prescription d).corner := by
  unfold hide
  split
  · rename_i _ _ e _
    rw [e]
    split <;> rfl
  · rfl

theorem hide_keep (q : State u v) {d} (h : (A.prescription d).corner ≠ none) :
    A.hide q hidden d = A.prescription d := by
  unfold hide
  cases e : A.prescription d with
  | free | prescribed => rfl
  | omitted => rw [e] at h; contradiction

theorem Indexed.hide (h : A.Indexed q) (paid : A.PaidRetained) :
    Layout.Indexed { A with prescription := A.hide q hidden } q := by
  have eq : (fun d => (A.hide q hidden d).corner.isSome) =
      fun d => (A.prescription d).corner.isSome :=
    funext fun d => congrArg Option.isSome (A.hide_corner hidden q d)
  refine ⟨h.keys,h.all,h.vertices,h.degree,h.paid,?_,?_,h.left,h.right,h.types,h.query⟩
  · intro z hz
    obtain ⟨l,r⟩ := paid z hz
    change _ ∧ (A.hide q hidden z.1).offset = 0 ∧ (A.hide q hidden z.2).offset = 0
    rw [hide_keep hidden q l,hide_keep hidden q r]
    exact h.charged z hz
  · have inv : Layout.inventory { A with prescription := A.hide q hidden } = A.inventory := by
      simp only [inventory,eq]
    rw [inv]
    exact h.corners

theorem PaidRetained.hide (h : A.PaidRetained) (q : State u v) :
    Layout.PaidRetained { A with prescription := A.hide q hidden } := by
  intro z hz
  change (A.hide q hidden z.1).corner ≠ none ∧ (A.hide q hidden z.2).corner ≠ none
  rw [A.hide_corner,A.hide_corner]
  exact h z hz

end Layout

namespace Angles

theorem Before.at_value {p : PoleSpec (Dart E)} {a : PortRecord p} {d n}
    (h : Before a d n) (eq : a.sectors = (next a.order).map g) : g d = n := by
  obtain ⟨f,he,hd,rfl⟩ := h
  exact List.map_inj_left.mp (eq.symm.trans he) _ ((next_perm _).mem_iff.mpr hd)

private theorem positive_other {xs : List Nat} (h : ∀ n ∈ xs, 0 < n)
    (len : 2 ≤ xs.length) {a} (ha : a ∈ xs) : a < xs.sum := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ha
  have one {ds : List Nat} (pos : ∀ n ∈ ds, 0 < n) : ds.length ≤ ds.sum := by
    induction ds with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have := pos _ List.mem_cons_self
      specialize ih (fun _ m => pos _ (List.mem_cons_of_mem _ m))
      rw [List.sum_cons,List.length_cons]
      omega
  have hl := one (ds:=l) fun _ m => h _ (List.mem_append_left _ m)
  have hr := one (ds:=r) fun _ m => h _
    (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  rw [List.length_append,List.length_cons] at len
  rw [List.sum_append,List.sum_cons]
  omega

theorem letter {p : PoleSpec (Dart E)} {a : PortRecord p} {d}
    (eq : a.sectors = (next a.order).map g) (m : d ∈ a.order) :
    ∃ t, (sectorSize t).toNat = g d := by
  have len : 2 ≤ a.sectors.length := by
    rw [a.sizes,List.length_append,a.block_perm.length_eq,a.rest_perm.length_eq]
    have := List.length_pos_iff.mpr p.inside_ne
    have := List.length_pos_iff.mpr p.outside_ne
    omega
  have hm : g d ∈ a.sectors := by
    rw [eq]
    exact List.mem_map_of_mem ((next_perm _).mem_iff.mpr m)
  have lo := a.positive _ hm
  have hi := positive_other a.positive len hm
  rw [a.total] at hi
  rcases (show g d = 1 ∨ g d = 2 ∨ g d = 3 by omega) with e | e | e
  · exact ⟨some .T,e.symm⟩
  · exact ⟨none,e.symm⟩
  · exact ⟨some .F,e.symm⟩

end Angles

namespace Wiring.Incidence
variable (I : W.Incidence P G l r q) {h : CommonAngles G l r q g}
    (e : ∀ j k (eq : B.model j = .frozen k),
      s k = ((I.frozen j k eq).1.record h,(I.frozen j k eq).2.record h))

include e in
theorem records_at (k : K) :
    (s k).1.sectors = (Angles.next (s k).1.order).map g ∧
    (s k).2.sectors = (Angles.next (s k).2.order).map g := by
  have one : ∃ j, B.model j = .frozen k := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (I.keys.mem_iff.mpr (I.used k))
    refine ⟨j,?_⟩
    cases t : B.model j <;> simp [t,Component.key] at hj ⊢
    exact hj.symm
  obtain ⟨j,hj⟩ := one
  rw [e j k hj]
  exact ⟨rfl,rfl⟩

include e in
theorem angle {p : D → Source} {ns : List Nat} {d : Dart E} {n}
    (a : Names (A.update s p ns) q d n) : g d = n := by
  rcases a with hu | hv | ⟨k,hu|hv⟩
  · exact hu.at_value h.portU
  · exact hv.at_value h.portV
  · exact hu.at_value (I.records_at e k).1
  · exact hv.at_value (I.records_at e k).2

variable [DecidableEq E]

include e in
theorem source (p : D → Source) (ns : List Nat) {d : Dart E} {k}
    (mem : d ∈ (s k).1.order ∨ d ∈ (s k).2.order) :
    ∃ t, (A.update s p ns).source q d = .prescribed t ∧ (sectorSize t).toNat = g d := by
  have any : ∃ t, Names (A.update s p ns) q d (sectorSize t).toNat := by
    obtain ⟨a,b⟩ := I.records_at e k
    rcases mem with hu | hv
    · obtain ⟨t,eq⟩ := Angles.letter a hu
      exact ⟨t,.inr (.inr ⟨k,.inl ⟨g,a,hu,eq.symm⟩⟩)⟩
    · obtain ⟨t,eq⟩ := Angles.letter b hv
      exact ⟨t,.inr (.inr ⟨k,.inr ⟨g,b,hv,eq.symm⟩⟩)⟩
  rcases (A.update s p ns).source_spec q d with free | ⟨t,src,found⟩
  · obtain ⟨t,ht⟩ := any
    exact ((Layout.source_free (A:=A.update s p ns) I.used).mp free t ht).elim
  · exact ⟨t,src,(I.angle e found).symm⟩

include e in
theorem omitted (p : D → Source) (ns : List Nat) (hidden : D → Option (Dart E))
    {x : D} {t : Option Letter} (src : p x = .omitted t)
    {d : Dart E} (key : hidden x = some d) {k}
    (mem : d ∈ (s k).1.order ∨ d ∈ (s k).2.order) :
    ∃ y, (A.update s p ns).hide q hidden x = .omitted y ∧ (sectorSize y).toNat = g d := by
  obtain ⟨y,hy,eq⟩ := I.source e p ns mem
  have hx : (A.update s p ns).prescription x = .omitted t := src
  exact ⟨y,by simp only [Layout.hide,hx,key,hy],eq⟩

end Wiring.Incidence
end ConvexOrthogonal.Oracle
