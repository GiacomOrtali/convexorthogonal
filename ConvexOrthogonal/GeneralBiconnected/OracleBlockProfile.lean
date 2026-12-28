import ConvexOrthogonal.GeneralBiconnected.OracleBlockFilter

/-! §5.3. Angular compatibility for a common cyclic order. The test
regards sectors as indexed by the following dart. Port records list
them after the preceding dart. Rotating both lists recovers the exact
compatibility predicate on pairs of darts and sector sizes. -/
namespace ConvexOrthogonal.Oracle
open Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v}
  {s : A.Setting} {a : PortRecord u} {b : PortRecord v} {g : Dart E → Nat}

private theorem next_eq (xs : List (Dart E)) : Angles.next xs = xs.rotate 1 := by
  cases xs with
  | nil => simp [Angles.next]
  | cons x xs =>
    rw [List.rotate_eq_drop_append_take (by simp)]
    rfl

theorem Angles.compatible (hu : a.sectors = (Angles.next a.order).map g)
    (hv : b.sectors = (Angles.next b.order).map g) (e : a.order.IsRotated b.order) :
    a.Compatible b := by
  obtain ⟨n,rotate⟩ := e
  have he : a.entries.IsRotated b.entries := by
    refine ⟨n,?_⟩
    change (List.zipWith Prod.mk a.order a.sectors).rotate n =
      List.zipWith Prod.mk b.order b.sectors
    rw [List.zipWith_rotate_distrib _ a.order a.sectors n a.sizes.symm,hu,hv,next_eq,next_eq,
      ← rotate,← List.map_rotate,List.rotate_rotate,List.rotate_rotate,Nat.add_comm]
  obtain ⟨x,y,l,r⟩ := Plane.Outer.split_rotation he
  exact ⟨x,y,l,r⟩

namespace Layout
variable [DecidableEq E]

def valuation (A : Layout D K E) (q : State u v) (s : A.Setting) : Dart E → Nat :=
  reserve (A.firstAnswer q s)

theorem extends_first (A : Layout D K E) (q : State u v) (s : A.Setting) :
    Extends (A.firstAnswer q s) (A.valuation q s) := by
  intro d n e
  rw [valuation,reserve,e]; rfl

theorem Filled.values (h : A.Filled q s) (all : ∀ k, k ∈ A.keys) :
    q.portU.sectors = (Angles.next q.portU.order).map (A.valuation q s) ∧
    q.portV.sectors = (Angles.next q.portV.order).map (A.valuation q s) ∧
    ∀ k, (s k).1.sectors = (Angles.next (s k).1.order).map (A.valuation q s) ∧
      (s k).2.sectors = (Angles.next (s k).2.order).map (A.valuation q s) := by
  have ext := A.extends_first q s
  exact ⟨h.1.read ext,h.2.1.read ext,
    fun k => ⟨(h.2.2 k (all k)).1.read ext,(h.2.2 k (all k)).2.read ext⟩⟩

theorem Filled.agrees (h : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    {d n} (m : Wiring.Names (A.setPorts s A.prescription) q d n) :
    A.valuation q s d = n := by
  obtain ⟨hu,hv,record⟩ := h.values all
  rcases m with i | i | ⟨k,i|i⟩
  · exact i.at_value hu
  · exact i.at_value hv
  · exact i.at_value (record k).1
  · exact i.at_value (record k).2

theorem Filled.prescribed (h : A.Filled q s) (all : ∀ k, k ∈ A.keys) {d}
    {k : K} (m : d ∈ (s k).1.order ∨ d ∈ (s k).2.order) :
    ∃ t, (A.setPorts s A.prescription).sharedSource q [d] = .prescribed t ∧
      A.valuation q s d = (sectorSize t).toNat := by
  have any : ∃ t, Wiring.Names (A.setPorts s A.prescription) q d (sectorSize t).toNat := by
    obtain ⟨a,b⟩ := (h.values all).2.2 k
    rcases m with hu | hv
    · obtain ⟨t,eq⟩ := Angles.letter a hu
      exact ⟨t,.inr (.inr ⟨k,.inl ⟨_,a,hu,eq.symm⟩⟩)⟩
    obtain ⟨t,eq⟩ := Angles.letter b hv
    exact ⟨t,.inr (.inr ⟨k,.inr ⟨_,b,hv,eq.symm⟩⟩)⟩
  rcases (A.setPorts s A.prescription).sharedSource_spec q [d] with free | ⟨t,e,yes⟩
  · obtain ⟨t,m⟩ := any
    exact ((sharedSource_free (A:=A.setPorts s A.prescription) all [d]).mp free t
      (by simpa only [List.mem_singleton,forall_eq] using m)).elim
  exact ⟨t,e,h.agrees all (yes d List.mem_cons_self)⟩

end Layout
end ConvexOrthogonal.Oracle
