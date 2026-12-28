import ConvexOrthogonal.GeneralBiconnected.OracleBlockIndex

/-! §5.3. One indexed entry per tuple of records. Its construction
uses no representative of any child rotation system. In a particular
cut of the skeleton, a common set of records provides the names of
all entering sectors and identifies the omitted angles. -/
namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle Prescriptions
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q)
    (s : T.layout.Setting) {G : Plane E} {l r : Side E} {H : T.Parts}

def baseEntry (h : T.Prepared L d q) (s : T.layout.Setting) : T.Entry L d q s where
  prescription := T.wiring.enforce q s
  indexed := h.faces.enforce_index s h.rows h.paid
  paid := (T.wiring.update s _ []).retained (h.faces.enforce_index s h.rows h.paid) h.paid
  frozen := h.frozen
  lenses := h.lenses

def uniform (h : T.Prepared L d q) (s : T.layout.Setting) : T.Entry L d q s :=
  let X := h.baseEntry s
  let A := T.layout.update s X.prescription []
  let hidden := T.wiring.hiddenFrom s
  { prescription := A.hide q hidden
    indexed := X.indexed.hide hidden X.paid
    paid := X.paid.hide hidden q
    frozen := h.frozen
    lenses := h.lenses }

theorem uniform_keep {t : T.cells} (keep : ((h.baseEntry s).prescription t).corner ≠ none) :
    (h.uniform s).prescription t = (h.baseEntry s).prescription t :=
  Layout.hide_keep (A:=T.layout.update s (h.baseEntry s).prescription []) _ q keep

theorem uniform_prescribed (I : T.wiring.Incidence H G l r q) (ok : I.Consistent s) :
    let p := (h.uniform s).prescription
    (T.wiring.setPorts s p).Prescribed (Wiring.Pieces.setPorts H s p) q := by
  intro p x hx
  let old := (h.baseEntry s).prescription
  have he := I.enforce_valid ok (List.nodup_append.mp (h.faces.distinct h.rows)).2.1 x hx
  have keep : (old (T.bundle.before x)).corner ≠ none := by
    obtain ⟨a,ha,hm⟩ := (T.wiring.update s old []).listed q hx
    exact ((h.baseEntry s).indexed.corner ha hm).1
  change p (T.bundle.before x) = .free ∨
    ∃ t, p (T.bundle.before x) = .prescribed t ∧
      Wiring.Names (T.layout.setPorts s p) q (Wiring.Pieces.route H x).start
        (sectorSize t).toNat
  have e : p (T.bundle.before x) = old (T.bundle.before x) := h.uniform_keep s keep
  rw [e]
  exact he

variable [DecidableEq J]

def UniformRows (h : T.Prepared L d q) (s : T.layout.Setting) (pin : T.cells → Option Int) : Prop :=
  let p := (h.uniform s).prescription
  Marked (T.layout.update s p []) pin ∧
  ∀ ds ∈ T.layout.vertices, (∃ j, (T.bundle.model j).Artificial ds) ∨
    ∃ xs ∈ T.wiring.vertices,
      Wiring.Balances (xs.flatMap ((T.wiring.update s p []).block q pin)) (ds.map (name pin))

theorem uniform_complete {pin : T.cells → Option Int} (angular : h.UniformRows s pin)
    (fees : List Nat) : (T.wiring.update s (h.uniform s).prescription fees).Complete q pin := by
  refine ⟨h.faces,?_,?_,?_,?_⟩
  · intro t n e
    cases angular.1 t n e with
    | prescribed mem src => exact .prescribed mem src
    | omitted mem src => exact .omitted mem src
    | lens loc hm => exact .lens ⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩ hm
  · intro ds hd
    rcases angular.2 ds hd with aux | ⟨xs,hx,e⟩
    · exact .inl aux
    exact .inr ⟨xs,hx,e⟩
  · intro t ht
    have eq := h.faces.enforce_keep s h.rows ht
    have keep : ((h.baseEntry s).prescription t).corner ≠ none := by
      change (T.wiring.enforce q s t).corner ≠ none
      rw [eq]
      rcases h.gadgets _ ht with src | ⟨_,_,_,src⟩ <;> rw [src] <;> decide
    have old := (h.uniform_keep s keep).trans eq
    rcases h.gadgets _ ht with src | ⟨c,loc,hm,src⟩
    · exact .inl (old.trans src)
    exact .inr ⟨c,⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩,hm,old.trans src⟩
  · intro l hl a ha
    obtain ⟨t,e,src,out⟩ := h.inactive _ hl a ha
    have old : (h.baseEntry s).prescription t = .prescribed none :=
      (T.wiring.enforce_out q s out).trans src
    have keep : ((h.baseEntry s).prescription t).corner ≠ none := by rw [old]; decide
    exact ⟨t,e,(h.uniform_keep s keep).trans old⟩

theorem uniform_registered (I : T.wiring.Incidence H G l r q) (ok : I.Consistent s)
    (ledger : (h.uniform s).make.prices ≠ none →
      T.bundle.Indexed { T.layout with lensFees := (h.uniform s).make.provisional } q ∧
      ∃ pin, h.UniformRows s pin) : (h.uniform s).Registered H := by
  refine ⟨h.source,h.uniform_prescribed s I ok,?_⟩
  intro price
  obtain ⟨idx,pin,ang⟩ := ledger price
  exact ⟨idx.setPorts s (h.uniform s).prescription,pin,h.uniform_complete s ang _⟩

end ConvexOrthogonal.SPQR.Mixed.Template.Prepared
