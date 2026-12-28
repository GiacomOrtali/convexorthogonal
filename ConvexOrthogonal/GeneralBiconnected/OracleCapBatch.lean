import ConvexOrthogonal.GeneralBiconnected.OraclePattern
import ConvexOrthogonal.GeneralBiconnected.OracleCapCut

/-! §5.3, the variant that tests every additional frozen request
for positive O cap count. The selected set is recorded by the
pattern index. This file connects extraction of the exact set from
a parent representation to the filter used by the integral solver. -/

namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {F : Wire D → Region E} {P : Region E}
    {T : Template J E} {s : T.layout.Setting} {H : T.Parts} {X : T.Entry L d q s}
    {R : Exposure J E} {i : Item E} {eligible : Finset J} [DecidableEq J] [DecidableEq E]

def Template.mask (T : Template J E) (C : Finset J) : T.keys → Bool :=
  let _ := T.eq
  T.bundle.capKeys C

theorem Template.Entry.Registered.capCut (registered : X.Registered H)
    (I : T.wiring.Incidence H i.1 i.2.left i.2.right q)
    (exposed : T.wiring.view H = R) (tags : T.wiring.Tagged q)
    (unfrozen : Wiring.Unfrozen T.bundle T.layout eligible (R.additional i eligible))
    (selected : Wiring.Selected H i s) (ports : Oracle.Ports q i) (small : Small i)
    (fu : Angles.Fresh i u) (fv : Angles.Fresh i v) :
    ∃ ns, X.make.prices = some ns ∧
      (X.make.withPrices ns).CapCutOf (T.mask (R.additional i eligible)) i := by
  let _ := T.eq
  obtain ⟨source,prescribed,ledger⟩ := registered
  let p := X.prescription
  let ns := X.make.provisional
  have split := I.split.update s p ns
  have tag := tags.update s p ns
  have records := selected.recordsWith I.frames p ns
  have unf := unfrozen.update s p ns
  rw [← exposed,← Wiring.view_update T.wiring H s p ns] at unf
  obtain ⟨fees,price⟩ := source.available split ports tag I.all
    (records.marks ports fu fv) small unf
  obtain ⟨idx,pin,full⟩ := ledger (by rw [price]; simp)
  have he : X.make.prices = some ns := by simp [ns,Placement.provisional,price]
  refine ⟨ns,he,?_⟩
  rw [← exposed]
  exact split.capCutOf ports tag idx fu fv records small (X.make.index ns) full unf prescribed

namespace Pattern
variable {p : Pattern J L d q}

theorem Describes.capCut
    (h : p.Describes i.1 i.2.left i.2.right R eligible (R.additional i eligible))
    (ports : Oracle.Ports q i) (small : Small i)
    (fu : Angles.Fresh i u) (fv : Angles.Fresh i v) (dis : Angles.Different u v) :
    ∃ s ∈ p.settings, ∃ ns, (p.make s).make.prices = some ns ∧
      ((p.make s).make.withPrices ns).CapCutOf (p.shape.mask (R.additional i eligible)) i := by
  let _ := p.shape.eq
  obtain ⟨H,I,view,tags,unfrozen,valid⟩ := h
  obtain ⟨s,_,ok,selected⟩ := I.scan ports fu fv dis
  obtain ⟨keep,reg⟩ := valid s ok
  exact ⟨s,(p.mem s).mpr keep,
    reg.capCut I view tags unfrozen selected ports small fu fv⟩

end Pattern

namespace Batch
variable {B : Batch J L d q} {C : B.I → Finset J} {sub : Inputs L d} {x y : V}

/-- The usual batch checks, with explicit identification of the set
of frozen non-pole edges at each index. -/
structure Selects (B : Batch J L d q) (C : B.I → Finset J)
    (F : Wire D → Region E) (P : Region E) : Prop where
  sound : ∀ a ∈ B.list, (B.pattern a).Sound F P
  frozen : ∀ a ∈ B.list, (B.pattern a).shape.bundle.Freezes (C a)
  orders : ∀ G l r, P G l r → PoleOrder G r.start q.portU.block → PoleOrder G l.start q.portV.block →
    ∃ (R : Exposure J E) (eligible : Finset J), ∀ chosen ∈ MessageBounds.choices eligible,
      ∃ a ∈ B.list, C a = chosen ∧ (B.pattern a).Describes G l r R eligible chosen

def masks (B : Batch J L d q) (C : B.I → Finset J) (sub : Inputs L d) :
    (B.catalog.book sub).Masks :=
  fun a => (B.pattern a.1.1).shape.mask (C a.1.1)

noncomputable def capValue (B : Batch J L d q) (C : B.I → Finset J) (sub : Inputs L d) :=
  (B.catalog.book sub).capValue (B.masks C sub)

omit [DecidableEq E] in
theorem Selects.filter (sel : B.Selects C F P) {a : B.I} (ma : a ∈ B.list)
    (s : (B.pattern a).shape.layout.Setting) (fees : List Nat)
    (z : Requests (((B.pattern a).make s).make.withPrices fees).child) :
    (((B.pattern a).make s).make.withPrices fees).marked
        ((B.pattern a).shape.mask (C a)) z = true ↔
      ∀ j ∈ C a, ∃ k, (B.pattern a).shape.bundle.model j = .frozen k ∧
        hasCap (z k) = true := by
  let _ := (B.pattern a).shape.eq
  exact (sel.frozen _ ma).exact_filter (((B.pattern a).make s).make.index fees)

omit [DecidableEq E] in
theorem Selects.covers (sel : B.Selects C F P) : B.Covers F P := by
  refine ⟨sel.sound,?_⟩
  intro G l r h hu hv
  obtain ⟨R,eligible,all⟩ := sel.orders G l r h hu hv
  refine ⟨R,eligible,?_⟩
  intro chosen m
  obtain ⟨a,ma,_,z⟩ := all chosen m
  exact ⟨a,ma,z⟩

theorem Selects.cuts (sel : B.Selects C F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (ok : CorrectIn F sub) :
    (B.catalog.book sub).CapCuts (B.masks C sub) P := by
  have fit := (B.static sel.covers).fits data hu hv ne
  intro i hi ports small
  obtain ⟨R,eligible,all⟩ := sel.orders _ _ _ hi ports.2.1.spec.1 ports.2.2.spec.1
  have showing : R.Shows i := by
    obtain ⟨a,_,_,H,I,view,_⟩ := all ∅ (by simp [MessageBounds.choices])
    rw [← view]
    exact I.split.shows
  obtain ⟨a,ma,e,layout⟩ := all _ (R.tested showing small eligible)
  obtain ⟨s,mem,ns,price,cut⟩ := layout.capCut ports small
    (fresh data hu hi) (fresh data hv hi) (different hu hv ne)
  have m : (⟨a,s⟩ : B.Key) ∈ B.catalog.choices :=
    (B.mem a s).mpr ⟨ma,((B.pattern a).mem s).mp mem⟩
  refine ⟨(⟨a,s⟩,ns),(Catalog.mem fit ok _ _).mpr ⟨m,price⟩,?_⟩
  rw [← e] at cut
  exact cut

theorem Selects.optimum (sel : B.Selects C F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (ok : CorrectIn F sub) (small : q.ThreeCapState) :
    B.capValue C sub = Plane.Removal.lookup true (Item.table P.items) q := by
  have fit := (B.static sel.covers).fits data hu hv ne
  exact Menu.capValue_correct (Catalog.covers fit ok) (Catalog.incoming fit ok)
    (sel.cuts data hu hv ne ok) small

end Batch
end ConvexOrthogonal.SPQR.Mixed
