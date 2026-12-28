import ConvexOrthogonal.GeneralBiconnected.OracleRecordCheck

/-! §5.3, the record filter. Check the orders at the frozen ports,
the angular information of every record, and local slack at ordinary
vertices. This is equivalent to existence of one common assignment on
a proper vertex partition. No angle or bend enumeration is needed. -/

namespace ConvexOrthogonal.Oracle
open Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G H : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting} {g : Dart E → Nat}
  {p : PoleSpec (Dart E)} {b : Series.Branch H}

namespace Angles.Place

def Matches (X : Place G l r q b p) (a : PortRecord p) :=
  a.block = b.darts ∧ a.rest = X.rest

instance [DecidableEq E] (X : Place G l r q b p) (a : PortRecord p) :
    Decidable (X.Matches a) := by
  unfold Matches
  infer_instance

private theorem eq_rec {a z : PortRecord p} (block : a.block = z.block)
    (rest : a.rest = z.rest) (sec : a.sectors = z.sectors) : a = z := by
  cases a; cases z
  simp only at block rest sec
  subst_vars
  rfl

theorem Matches.record {a : PortRecord p} {X : Place G l r q b p}
    (m : X.Matches a) (h : CommonAngles G l r q g)
    (val : a.sectors = (next a.order).map g) : a = X.record h := by
  apply eq_rec m.1 m.2
  rw [val,PortRecord.order,m.1,m.2]
  rfl

end Angles.Place

namespace Wiring.Incidence
variable [DecidableEq E] (I : W.Incidence P G l r q)

private def ifFrozen (m : Component D K E) (test : ∀ k, m = .frozen k → Bool) : Bool :=
  match m with
  | .frozen k => test k rfl
  | _ => true

omit [DecidableEq E] in
private theorem ifFrozen_iff (m : Component D K E) (test : ∀ k, m = .frozen k → Bool) :
    ifFrozen m test = true ↔ ∀ k (e : m = .frozen k), test k e = true := by
  cases m with
  | frozen k =>
    refine ⟨?_,fun h => h _ rfl⟩
    intro ok t e
    obtain rfl := Component.frozen.inj e
    exact ok
  | chain | lens => simp [ifFrozen]

def orderTest (s : A.Setting) (j : J) : Bool := ifFrozen (B.model j) fun k e =>
  decide ((I.frozen j k e).1.Matches (s k).1 ∧ (I.frozen j k e).2.Matches (s k).2)

def keep (s : A.Setting) : Bool :=
  B.keys.all (I.orderTest s) &&
  decide (A.Filled q s) &&
  decide (RowsFit G.vertices l r (A.firstAnswer q s))

theorem test_iff :
    I.keep s = true ↔
      (∀ j k (e : B.model j = .frozen k),
        (I.frozen j k e).1.Matches (s k).1 ∧ (I.frozen j k e).2.Matches (s k).2) ∧
      A.Filled q s ∧ RowsFit G.vertices l r (A.firstAnswer q s) := by
  simp only [keep,Bool.and_eq_true,List.all_eq_true,orderTest,ifFrozen_iff,
    decide_eq_true_eq,I.all,forall_true_left,and_assoc]

theorem keep_of_consistent (h : I.Consistent s) : I.keep s = true := by
  obtain ⟨g,common,e⟩ := h
  refine I.test_iff.mpr ⟨?_,I.filled e,?_⟩
  · intro j k eq
    rw [e j k eq]
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · intro ds m ord
    exact CompatibleRow.room (common.vertex _ m ord) (I.agrees e)

theorem consistent_of_keep (nd : G.vertices.flatten.Nodup) (h : I.keep s = true) :
    I.Consistent s := by
  obtain ⟨order,⟨a,b,ports⟩,valid⟩ := I.test_iff.mp h
  obtain ⟨g,ext,rows⟩ := valid.extend nd
  let common : CommonAngles G l r q g := ⟨a.read ext,b.read ext,rows⟩
  refine ⟨g,common,?_⟩
  intro j k eq
  obtain ⟨m,n⟩ := order j k eq
  obtain ⟨hu,hv⟩ := ports k (I.used k)
  exact Prod.ext (m.record common (hu.read ext)) (n.record common (hv.read ext))

theorem keep_iff (nd : G.vertices.flatten.Nodup) : I.keep s = true ↔ I.Consistent s :=
  ⟨I.consistent_of_keep nd,I.keep_of_consistent⟩

end Wiring.Incidence
end ConvexOrthogonal.Oracle
