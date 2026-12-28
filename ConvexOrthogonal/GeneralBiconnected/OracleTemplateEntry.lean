import ConvexOrthogonal.GeneralBiconnected.OraclePaidRows
import ConvexOrthogonal.GeneralBiconnected.OracleTemplates

/-! §5.3, constructing an entry of the rigid-node catalog. An
unpriced template already names the positions of the two exposed
walks, the quadrilaterals, and the frozen and paid children. For each
tuple of port records, set the entering sectors by lookup. The resulting
placement is indexed and every paid chain position is retained. -/

namespace ConvexOrthogonal.SPQR.Mixed.Template
open Oracle Prescriptions
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}

/-- Geometry and links before selecting the frozen records. Inactive
padding can contain only flat sectors away from actual joints.
The original prescription supplies the omitted sectors. -/
structure Prepared (T : Template J E) (L : SPQR.Ports D) (d : Direction D.tree)
    (q : State u v) where
  rows : T.layout.Indexed q
  faces : T.wiring.CoversFaces
  paid : (T.bundle.keys.flatMap (fun j => (T.bundle.model j).paid)).Perm T.layout.paid
  frozen : ∀ k, Link L d (T.layout.child k).u (T.layout.child k).v
  lenses : List (LensRef D d)
  source : ∀ r ∈ lenses, ∃ j x, T.bundle.model j = .lens x ∧ r.base = x.graph ∧
    (L r.wire).1 = x.u ∧ (L r.wire).2 = x.v
  gadgets : ∀ t ∈ T.bundle.cells, T.layout.prescription t = .free ∨
    ∃ c : LensCells T.cells, c.Located T.layout ∧ t ∈ c.inner ∧
      T.layout.prescription t = .prescribed (some .T)
  inactive : ∀ l ∈ T.layout.inactive, ∀ a ∈ l, ∃ t,
    a = .inl t ∧ T.layout.prescription t = .prescribed none ∧
    t ∉ T.wiring.joins.map T.bundle.before

namespace Prepared
variable [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q)
    (H : T.Parts) (s : T.layout.Setting)

def entry (h : T.Prepared L d q) (H : T.Parts) (s : T.layout.Setting) : T.Entry L d q s where
  prescription := T.wiring.prescribe H q s T.layout.prescription
  indexed := h.faces.index H s [] h.rows h.paid
  paid := (T.wiring.update s _ []).retained (h.faces.index H s [] h.rows h.paid) h.paid
  frozen := h.frozen
  lenses := h.lenses

theorem prescribed (fees : List Nat) :
    let p := (h.entry H s).prescription
    (T.wiring.update s p fees).Prescribed (Wiring.Pieces.update H s p fees) q :=
  h.faces.prescribed H s fees h.rows

theorem lookup (fees : List Nat) :
    (T.layout.update s (h.entry H s).prescription fees).Indexed q :=
  h.faces.index H s fees h.rows h.paid

variable [DecidableEq J]

/-- What is left to check at the vertices for this choice. Each
ordinary row is compared by names and constants, independently of
any actual flow or partial representation. -/
def Angular (h : T.Prepared L d q) (H : T.Parts) (s : T.layout.Setting)
    (pin : T.cells → Option Int) : Prop :=
  let p := (h.entry H s).prescription
  Marked (T.layout.update s p []) pin ∧
  ∀ ds ∈ T.layout.vertices, (∃ j, (T.bundle.model j).Artificial ds) ∨
    ∃ xs ∈ T.wiring.vertices,
      (xs.flatMap ((T.wiring.update s p []).block q pin)).Perm (ds.map (name pin))

omit [DecidableEq E] [DecidableEq T.cells] [DecidableEq J] in
private theorem located {c : LensCells T.cells} (loc : c.Located T.layout)
    (p : T.cells → Source) (fees : List Nat) :
    c.Located (T.layout.update s p fees) :=
  ⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩

omit [DecidableEq E] [DecidableEq T.cells] [DecidableEq J] in
private theorem marks (p : T.cells → Source) (fees : List Nat) {pin : T.cells → Option Int}
    (m : Marked (T.layout.update s p []) pin) : Marked (T.layout.update s p fees) pin := by
  intro t n e
  cases m t n e with
  | prescribed mem src => exact .prescribed mem src
  | omitted mem src => exact .omitted mem src
  | lens loc hm => exact .lens ⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩ hm

theorem complete {pin : T.cells → Option Int} (angular : h.Angular H s pin) (fees : List Nat) :
    (T.wiring.update s (h.entry H s).prescription fees).Complete q pin := by
  refine ⟨h.faces,marks _ _ _ angular.1,?_,?_,?_⟩
  · intro ds hd
    rcases angular.2 ds hd with aux | ⟨xs,hx,e⟩
    · exact .inl aux
    exact .inr ⟨xs,hx,Wiring.balance_of_perm e⟩
  · intro t ht
    have eq := h.faces.keep H s h.rows ht
    rcases h.gadgets _ ht with src | ⟨c,loc,hm,src⟩
    · exact .inl (eq.trans src)
    exact .inr ⟨c,located s loc _ _,hm,eq.trans src⟩
  · intro l hl a ha
    obtain ⟨t,e,src,out⟩ := h.inactive _ hl a ha
    exact ⟨t,e,(T.wiring.prescribe_out H q s _ out).trans src⟩

/-- Only the original unmodified component inventory has to be
priced. The updated prescriptions and the paid positions need no
new coverage assumption. -/
theorem registered (ledger : (h.entry H s).make.prices ≠ none →
    T.bundle.Indexed { T.layout with lensFees := (h.entry H s).make.provisional } q ∧
      ∃ pin, h.Angular H s pin) : (h.entry H s).Registered H := by
  refine ⟨h.source,h.prescribed H s [],?_⟩
  intro price
  obtain ⟨idx,pin,ang⟩ := ledger price
  exact ⟨idx.setPorts s (h.entry H s).prescription,pin,h.complete H s ang _⟩

end Prepared
end ConvexOrthogonal.SPQR.Mixed.Template
