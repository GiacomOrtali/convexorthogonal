import ConvexOrthogonal.GeneralBiconnected.OracleBlockSignals

/-! §5.3. Constant labels on the rows of the angular test. Slots for
the four angles of a lens may be free, yet the temporary face forces
all four sector sizes to one. The labels of omitted angles and the
prescribed joins are read directly from the generated entry. -/
namespace ConvexOrthogonal
namespace Oracle.Bundle
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {u v : PoleSpec (Dart E)} {q : State u v} [DecidableEq D]

def quadrilaterals (B : Bundle J D K E) : List D :=
  B.keys.flatMap fun j => match B.model j with
    | .lens x => x.cells.inner
    | _ => []

def pin (B : Bundle J D K E) (A : Layout D K E) (d : D) : Option Int :=
  if d ∈ A.vertices.flatten then match A.prescription d with
  | .prescribed t | .omitted t => some (sectorSize t)
  | .free => if d ∈ B.quadrilaterals then some 1 else none
  else none

theorem Indexed.marked (idx : B.Indexed A q) : Marked A (B.pin A) := by
  intro d n e
  rw [pin] at e
  split at e
  · rename_i mem
    cases t : A.prescription d with
    | prescribed x =>
      rw [t] at e
      exact Option.some.inj e ▸ Pinned.prescribed mem t
    | omitted x =>
      rw [t] at e
      exact Option.some.inj e ▸ Pinned.omitted mem t
    | free =>
      rw [t] at e
      simp only [ite_eq_iff,Option.some.injEq,reduceCtorEq,and_false,or_false] at e
      obtain ⟨hit,rfl⟩ := e
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hit
      have ready := idx.ready j
      cases h : B.model j with
      | chain | frozen => simp [h] at hj
      | lens x =>
        rw [h] at ready
        rw [h] at hj
        exact .lens ready.1 hj
  · contradiction

end Oracle.Bundle

namespace SPQR.Mixed.Template.Prepared
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q) (s : T.layout.Setting)

def signals (h : T.Prepared L d q) (s : T.layout.Setting) : T.cells → Option Int :=
  T.bundle.pin (T.layout.update s (h.uniform s).prescription [])

theorem pins : T.wiring.Pins q s (h.signals s) := by
  intro x hx t eq
  obtain ⟨a,ma,m⟩ := T.wiring.listed q hx
  obtain ⟨_,l,ml,e⟩ := h.rows.corner ma m
  have hit : T.bundle.before x ∈ T.layout.vertices.flatten := List.mem_flatten.mpr ⟨_,ml,e⟩
  have old : (h.baseEntry s).prescription (T.bundle.before x) = .prescribed t := eq
  have keep : ((h.baseEntry s).prescription (T.bundle.before x)).corner ≠ none := by
    rw [old]; exact Option.some_ne_none _
  have val := (h.uniform_keep s keep).trans old
  simp only [signals,Bundle.pin,Layout.update,Layout.setPorts,hit,↓reduceIte,val]

theorem marked {ns : List Nat} (idx : T.bundle.Indexed { T.layout with lensFees := ns } q)
    (fees : List Nat) : Marked (T.layout.update s (h.uniform s).prescription fees) (h.signals s) := by
  have m := (idx.setPorts s (h.uniform s).prescription).marked
  intro x n e
  cases m x n e with
  | prescribed mem src => exact .prescribed mem src
  | omitted mem src => exact .omitted mem src
  | lens loc hm => exact .lens ⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩ hm

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal
