import ConvexOrthogonal.GeneralBiconnected.MixedLayout

/-! §5.3. Assemble the finite list of arrangements, discarding
precisely the choices for which a lens fee is unavailable. The cut
and gluing obligations below contain no incoming table or solver. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Oracle
variable {N E V : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v}

structure Catalog (L : SPQR.Ports D) (d : Direction D.tree) (q : State u v) where
  J : Type
  choices : List J
  atIndex : J → Placement L d q

namespace Catalog
variable (M : Catalog L d q) (F : Wire D → Region E) (P : Region E)

structure Fits : Prop where
  link : ∀ j ∈ M.choices, (M.atIndex j).Linked F
  glue : ∀ j ∈ M.choices, ∀ fees, (M.atIndex j).prices = some fees →
    ((M.atIndex j).withPrices fees).Glues q P
  cut : ∀ i, P.items i → Oracle.Ports q i → Small i →
    ∃ j ∈ M.choices, ∃ fees, (M.atIndex j).prices = some fees ∧
      ((M.atIndex j).withPrices fees).CutOf i

variable [DecidableEq E]

def book (sub : Inputs L d) : Menu q where
  J := M.J × List Nat
  choices := M.choices.filterMap fun j =>
    ((M.atIndex j).collect sub).map (fun fees => (j,fees))
  atChoice j := (M.atIndex j.1).make sub j.2

variable {F P M} {sub : Inputs L d}

theorem mem (h : M.Fits F P) (ok : CorrectIn F sub) (j : M.J) (fees : List Nat) :
    (j,fees) ∈ (M.book sub).choices ↔ j ∈ M.choices ∧ (M.atIndex j).prices = some fees := by
  change (j,fees) ∈ (M.choices.filterMap fun i =>
    ((M.atIndex i).collect sub).map (fun ns => (i,ns))) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,eq⟩
    obtain ⟨ns,hns,e⟩ := Option.map_eq_some_iff.mp eq
    cases e
    exact ⟨hi,((M.atIndex j).read_prices F (h.link j hi) ok).symm.trans hns⟩
  · rintro ⟨hj,eq⟩
    exact ⟨j,hj,by rw [(M.atIndex j).read_prices F (h.link j hj) ok,eq]; rfl⟩

theorem covers (h : M.Fits F P) (ok : CorrectIn F sub) : (M.book sub).Covers P := by
  constructor
  · intro j hj
    obtain ⟨i,fees⟩ := j
    obtain ⟨hi,e⟩ := (mem h ok i fees).mp hj
    exact h.glue i hi fees e
  · intro i hi ports small
    obtain ⟨j,m,fees,e,cut⟩ := h.cut i hi ports small
    exact ⟨(j,fees),(mem h ok j fees).mpr ⟨m,e⟩,cut⟩

theorem incoming (h : M.Fits F P) (ok : CorrectIn F sub) : (M.book sub).Incoming := by
  rintro ⟨i,fees⟩ hi k
  have link := h.link i ((mem h ok i fees).mp hi).1
  change Closed (Item.table ((M.atIndex i).layout.child k).family)
    (((M.atIndex i).frozen k).fetch sub)
  rw [link.1 k]
  exact ((M.atIndex i).frozen k).correct F ok

end Catalog

abbrev Rigid (L : SPQR.Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E)) :=
  ∀ q : State u v, q.ThreeCapState → Catalog L d q

namespace Rigid
variable [DecidableEq E]

noncomputable def compute (R : Rigid L d u v) (sub : Inputs L d) : Rows u v :=
  Oracle.evaluate (Oracle.extend fun q h => (R q h).book sub)

theorem closed (R : Rigid L d u v) {sub : Inputs L d} {F : Wire D → Region E}
    {P : Region E} (h : ∀ q k, (R q k).Fits F P) (ok : CorrectIn F sub) :
    Closed (Item.table P.items) (Rows.read (compute R sub)) :=
  Oracle.closed_extend (fun q k => Catalog.covers (h q k) ok)
    (fun q k => Catalog.incoming (h q k) ok)

end Rigid
end ConvexOrthogonal.SPQR.Mixed
