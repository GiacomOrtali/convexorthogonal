import ConvexOrthogonal.GeneralBiconnected.OracleTemplateEntry
import ConvexOrthogonal.GeneralBiconnected.OracleHidden

/-! §5.3, the angular assignments of an R-catalog entry. Compute both
the prescribed corners between blocks and the omitted angles within
the frozen blocks. The latter are indexed by their entering darts.
The complete mapping of omitted angles to darts is still an input
of the skeleton template. -/

namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle Prescriptions
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q)
    (H : T.Parts) (s : T.layout.Setting) (hidden : T.cells → Option (Dart E))

def generate (h : T.Prepared L d q) (H : T.Parts) (s : T.layout.Setting)
    (hidden : T.cells → Option (Dart E)) : T.Entry L d q s :=
  let X := h.entry H s
  let A := T.layout.update s X.prescription []
  { prescription := A.hide q hidden
    indexed := X.indexed.hide hidden X.paid
    paid := X.paid.hide hidden q
    frozen := h.frozen
    lenses := h.lenses }

theorem retained {t : T.cells} (keep : ((h.entry H s).prescription t).corner ≠ none) :
    (h.generate H s hidden).prescription t = (h.entry H s).prescription t :=
  Layout.hide_keep (A:=T.layout.update s (h.entry H s).prescription []) hidden q keep

theorem generate_prescribed :
    let p := (h.generate H s hidden).prescription
    (T.wiring.setPorts s p).Prescribed (Wiring.Pieces.setPorts H s p) q := by
  intro p x hx
  let old := (h.entry H s).prescription
  have ok := h.prescribed H s [] x hx
  have keep : (old (T.bundle.before x)).corner ≠ none := by
    obtain ⟨a,ha,hm⟩ := (T.wiring.update s old []).listed q hx
    exact ((h.entry H s).indexed.corner ha hm).1
  change p (T.bundle.before x) = .free ∨
    ∃ t, p (T.bundle.before x) = .prescribed t ∧
      Wiring.Names (T.layout.setPorts s p) q (Wiring.Pieces.route H x).start
        (sectorSize t).toNat
  have e : p (T.bundle.before x) = old (T.bundle.before x) := h.retained H s hidden keep
  rw [e]
  exact ok

variable [DecidableEq J]

/-- Match each ordinary row by signals. The statement concerns the
actual computed prescription, so omitted positions need no fixed
angle before enumeration. -/
def Rows (h : T.Prepared L d q) (H : T.Parts) (s : T.layout.Setting)
    (hidden : T.cells → Option (Dart E)) (pin : T.cells → Option Int) : Prop :=
  let p := (h.generate H s hidden).prescription
  Marked (T.layout.update s p []) pin ∧
  ∀ ds ∈ T.layout.vertices, (∃ j, (T.bundle.model j).Artificial ds) ∨
    ∃ xs ∈ T.wiring.vertices,
      (xs.flatMap ((T.wiring.update s p []).block q pin)).Perm (ds.map (name pin))

theorem generate_complete {pin : T.cells → Option Int} (angular : h.Rows H s hidden pin)
    (fees : List Nat) :
    (T.wiring.update s (h.generate H s hidden).prescription fees).Complete q pin := by
  refine ⟨h.faces,?_,?_,?_,?_⟩
  · intro t n e
    cases angular.1 t n e with
    | prescribed mem src => exact .prescribed mem src
    | omitted mem src => exact .omitted mem src
    | lens loc hm => exact .lens ⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩ hm
  · intro ds hd
    rcases angular.2 ds hd with aux | ⟨xs,hx,e⟩
    · exact .inl aux
    exact .inr ⟨xs,hx,Wiring.balance_of_perm e⟩
  · intro t ht
    have eq := h.faces.keep H s h.rows ht
    have keep : ((h.entry H s).prescription t).corner ≠ none := by
      change (T.wiring.prescribe H q s T.layout.prescription t).corner ≠ none
      rw [eq]
      rcases h.gadgets _ ht with src | ⟨_,_,_,src⟩ <;> rw [src] <;> decide
    have old := (h.retained H s hidden keep).trans eq
    rcases h.gadgets _ ht with src | ⟨c,loc,hm,src⟩
    · exact .inl (old.trans src)
    exact .inr ⟨c,⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩,hm,old.trans src⟩
  · intro l hl a ha
    obtain ⟨t,e,src,out⟩ := h.inactive _ hl a ha
    have old : (h.entry H s).prescription t = .prescribed none :=
      (T.wiring.prescribe_out H q s _ out).trans src
    have keep : ((h.entry H s).prescription t).corner ≠ none := by rw [old]; decide
    exact ⟨t,e,(h.retained H s hidden keep).trans old⟩

theorem generate_registered (ledger : (h.generate H s hidden).make.prices ≠ none →
    T.bundle.Indexed { T.layout with lensFees := (h.generate H s hidden).make.provisional } q ∧
      ∃ pin, h.Rows H s hidden pin) : (h.generate H s hidden).Registered H := by
  refine ⟨h.source,h.generate_prescribed H s hidden,?_⟩
  intro price
  obtain ⟨idx,pin,ang⟩ := ledger price
  exact ⟨idx.setPorts s (h.generate H s hidden).prescription,pin,
    h.generate_complete H s hidden ang _⟩

end ConvexOrthogonal.SPQR.Mixed.Template.Prepared
