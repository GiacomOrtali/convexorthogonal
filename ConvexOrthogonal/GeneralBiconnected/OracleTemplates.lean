import ConvexOrthogonal.GeneralBiconnected.OracleStatic
import ConvexOrthogonal.GeneralBiconnected.OraclePortUpdate
import ConvexOrthogonal.GeneralBiconnected.OracleCatalog

/-! §5.3. Conditions on a finite catalog before we have a partial
representation. For each marked embedding it suffices to cover
the two exposed walks, all tested subsets of eligible children, and
the finite lists of consistent frozen records. No predicate in these
conditions requires the existence of a shape or a face test. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {a : Placement L d q}
    {F : Wire D → Region E} {P : Region E} {i : Item E} {M : Catalog L d q}
    {G : Plane E} {l r : Side E} {R : Exposure J E} {eligible chosen : Finset J}

/-- Before specifying the frozen records, the pole tests fix which
keys they belong to. This leaves only the sector prescriptions to
write into the layout. -/
structure Template (J E : Type) where
  cells : Type
  keys : Type
  eq : DecidableEq keys
  layout : Oracle.Layout cells keys E
  bundle : Bundle J cells keys E
  wiring : Wiring bundle layout

namespace Template
variable {T : Template J E}

structure Entry (T : Template J E) (L : SPQR.Ports D) (d : Direction D.tree)
    (q : State u v) (s : T.layout.Setting) where
  prescription : T.cells → Prescriptions.Source
  indexed : (T.layout.update s prescription []).Indexed q
  paid : (T.layout.update s prescription []).PaidRetained
  frozen : ∀ k, Link L d (T.layout.child k).u (T.layout.child k).v
  lenses : List (LensRef D d)

variable {s : T.layout.Setting}

def Entry.make (X : T.Entry L d q s) : Placement L d q :=
  ⟨T.cells,T.keys,T.eq,T.layout.update s X.prescription [],X.indexed,X.paid,
    X.frozen,X.lenses⟩

abbrev Parts (T : Template J E) := Wiring.Pieces T.bundle T.layout

/-- The structural ledger is tested when all offset lookups return
a value. There is no requirement that they do. -/
def Entry.Registered [DecidableEq J] (X : T.Entry L d q s) (H : T.Parts) : Prop :=
  X.make.RequestsFor T.bundle ∧
  (T.wiring.setPorts s X.prescription).Prescribed
    (Wiring.Pieces.setPorts H s X.prescription) q ∧
  (X.make.prices ≠ none →
    T.bundle.Indexed (T.layout.update s X.prescription X.make.provisional) q ∧
    ∃ pin, (T.wiring.update s X.prescription X.make.provisional).Complete q pin)

/-- An entire set of static checks for a particular expanded plane
and a particular frozen subset. Entry.make stores an actual member
of the catalog, with its particular choices of ports and masks. -/
def Listed [DecidableEq J] [DecidableEq E] (T : Template J E) (M : Catalog L d q)
    (G : Plane E) (l r : Side E) (R : Exposure J E) (eligible chosen : Finset J) : Prop :=
  let _ := T.eq
  ∃ (H : T.Parts) (I : T.wiring.Incidence H G l r q),
    T.wiring.view H = R ∧ T.wiring.Tagged q ∧
    Wiring.Unfrozen T.bundle T.layout eligible chosen ∧
    ∀ s ∈ T.layout.settings I.used, I.Consistent s →
      ∃ j ∈ M.choices, ∃ X : T.Entry L d q s, M.atIndex j = X.make ∧ X.Registered H

variable [DecidableEq J]

theorem Entry.Registered.reads {X : T.Entry L d q s} {H : T.Parts}
    (registered : X.Registered H)
    (I : T.wiring.Incidence H i.1 i.2.left i.2.right q)
    (exposed : T.wiring.view H = R) (tags : T.wiring.Tagged q)
    (unfrozen : Wiring.Unfrozen T.bundle T.layout eligible chosen)
    (selected : Wiring.Selected H i s) : X.make.Reads i R eligible chosen := by
  obtain ⟨source,prescribed,ledger⟩ := registered
  classical
  by_cases priced : X.make.prices ≠ none
  · obtain ⟨idx,pin,full⟩ := ledger priced
    exact ⟨T.bundle,T.wiring.update s X.prescription X.make.provisional,
      Wiring.Pieces.update H s X.prescription X.make.provisional,pin,
      I.all,source,tags.update s X.prescription X.make.provisional,
      I.split.update s X.prescription X.make.provisional,exposed,
      selected.recordsWith I.frames X.prescription X.make.provisional,prescribed,unfrozen.update s X.prescription X.make.provisional,fun _ => ⟨idx,full⟩⟩
  · exact ⟨T.bundle,T.wiring.update s X.prescription X.make.provisional,
      Wiring.Pieces.update H s X.prescription X.make.provisional,fun _ => none,
      I.all,source,tags.update s X.prescription X.make.provisional,
      I.split.update s X.prescription X.make.provisional,exposed,
      selected.recordsWith I.frames X.prescription X.make.provisional,prescribed,unfrozen.update s X.prescription X.make.provisional,
      fun h => False.elim (priced h)⟩

variable [DecidableEq E]

theorem Listed.shows (h : T.Listed M i.1 i.2.left i.2.right R eligible chosen) :
    R.Shows i := by
  obtain ⟨_,I,rfl,_⟩ := h
  exact I.split.shows

theorem Listed.reads (h : T.Listed M i.1 i.2.left i.2.right R eligible chosen)
    (ports : Oracle.Ports q i) (fu : Angles.Fresh i u) (fv : Angles.Fresh i v)
    (dis : Angles.Different u v) :
    ∃ j ∈ M.choices, (M.atIndex j).Reads i R eligible chosen := by
  let _ := T.eq
  obtain ⟨H,I,exposed,tags,unfrozen,listed⟩ := h
  obtain ⟨s,mem,consistent,selected⟩ := I.scan ports fu fv dis
  obtain ⟨j,m,X,e,registered⟩ := listed s mem consistent
  exact ⟨j,m,by rw [e]; exact registered.reads I exposed tags unfrozen selected⟩

end Template

theorem different {x y : V} (hu : Lens.AtPort D d.src d.dst x u)
    (hv : Lens.AtPort D d.src d.dst y v) (ne : x ≠ y) : Angles.Different u v := by
  intro t a b
  have eqU : Lens.atVertex D x t := (List.mem_append.mp a).elim
    (fun h => ((hu.inside _).mp h).2) (fun h => ((hu.outside _).mp h).2)
  have eqV : Lens.atVertex D y t := (List.mem_append.mp b).elim
    (fun h => ((hv.inside _).mp h).2) (fun h => ((hv.outside _).mp h).2)
  exact ne (eqU.symm.trans eqV)

variable [DecidableEq J] [DecidableEq E]

structure Catalog.Static (J : Type) [DecidableEq J] (M : Catalog L d q)
    (F : Wire D → Region E) (P : Region E) : Prop where
  link : ∀ j ∈ M.choices, (M.atIndex j).Linked F
  expand : ∀ j ∈ M.choices, (M.atIndex j).ExpandsTo J P
  list : ∀ G l r, P G l r → PoleOrder G r.start q.portU.block → PoleOrder G l.start q.portV.block →
    ∃ (R : Exposure J E) (eligible : Finset J), ∀ chosen ∈ MessageBounds.choices eligible,
      ∃ T : Template J E, T.Listed M G l r R eligible chosen

namespace Catalog.Static
variable {x y : V}

theorem enumerates (static : M.Static J F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.Enumerates J F P := by
  refine ⟨static.link,static.expand,?_⟩
  intro i hi ports _
  obtain ⟨R,eligible,all⟩ := static.list _ _ _ hi ports.2.1.spec.1 ports.2.2.spec.1
  obtain ⟨_,listed⟩ := all ∅ (by simp [MessageBounds.choices])
  refine ⟨R,eligible,listed.shows,?_⟩
  intro C hc _
  obtain ⟨_,h⟩ := all C hc
  exact h.reads ports (fresh data hu hi) (fresh data hv hi) (different hu hv ne)

theorem fits (static : M.Static J F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.Fits F P :=
  (static.enumerates data hu hv ne).fits data hu hv

theorem optimum (static : M.Static J F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) {sub : Inputs L d} (ok : CorrectIn F sub) (small : q.ThreeCapState) :
    (M.book sub).value = Plane.Removal.lookup true (Item.table P.items) q :=
  (static.enumerates data hu hv ne).optimum data hu hv ok small

end Catalog.Static
end ConvexOrthogonal.SPQR.Mixed
