import ConvexOrthogonal.GeneralBiconnected.OracleException
import ConvexOrthogonal.GeneralBiconnected.MixedLayout

/-! §5.3. On the restriction of a parent representation to the
non-frozen children, the list of lens prices exists. This is proved
*before* requiring a priced bundle or reading any incoming table.
Thus skipping a placement with an infinite lens fee cannot remove
the placement extracted from such a restriction. -/
namespace ConvexOrthogonal
namespace Oracle
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

private theorem installed_fee {x : LensData D E}
    (ins : (Component.lens x).Installed A i) (free : Lens.CapFree i.2) :
    Table.Below (Lens.Embedding.offset x.graph x.u x.v) (Item.cost i) := by
  obtain ⟨s,hs,_,_,kind⟩ := ins.positioned
  obtain ⟨fix,rot,conn,nc,reg⟩ := ins.member
  have w : Lens.Embedding.Witness x.graph i.2 s x.role :=
    ⟨fix,rot,conn,nc,reg.sides hs.2.2.2.1 hs.2.2.2.2,hs,hs.1.trans kind,free⟩
  exact (Lens.Embedding.collapse x.hu x.hv x.iu x.iv w x.portU.block_perm x.portV.block_perm).1

namespace Wiring
variable {P : Pieces B A} [DecidableEq J] [DecidableEq E]

theorem Split.fee (split : W.Split P i) (ports : Ports q i) (tags : W.Tagged q)
    (all : ∀ j, j ∈ B.keys) (marks : Marks P i) (small : Small i) {eligible : Finset J}
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    {j x} (lens : B.model j = .lens x) :
    Table.Below (Lens.Embedding.offset x.graph x.u x.v) ((P j).graph.cost i.2.shape) := by
  obtain ⟨z,e,t,_,ins,use⟩ := (split.located_all ports tags all marks j).restrict small
  have free := tags.free all ports unfrozen lens z t
    (congrArg₂ Side.word use.left.symm e) (congrArg₂ Side.word use.right.symm e)
  have ih : (Component.lens x).Installed A ⟨(P j).graph,z⟩ := by rw [← lens]; exact ins
  rw [← e]
  exact installed_fee ih free

end Wiring
end Oracle

namespace SPQR.Mixed
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {a : Placement L d q}
    {B : Bundle J a.cells a.keys E} {ns : List Nat} {W : Wiring B (a.withPrices ns)}
    {P : Wiring.Pieces B (a.withPrices ns)} {i : Item E}

/-- The list of incoming price requests refers to actual lens
positions with precisely the given bases and oriented poles. -/
def Placement.RequestsFor (a : Placement L d q) (B : Bundle J a.cells a.keys E) :=
  ∀ r ∈ a.lenses, ∃ j x, B.model j = .lens x ∧ r.base = x.graph ∧
    (L r.wire).1 = x.u ∧ (L r.wire).2 = x.v

theorem Placement.finite (h : ∀ r ∈ a.lenses, ∃ n, r.ideal L = some n) :
    ∃ ns, a.prices = some ns := by
  unfold prices
  generalize a.lenses = xs at *
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨n,e⟩ := h r List.mem_cons_self
    obtain ⟨ns,t⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    exact ⟨n::ns,by rw [List.mapM_cons,e,t]; rfl⟩

variable [DecidableEq E] [DecidableEq J]

theorem Placement.RequestsFor.available (source : a.RequestsFor B)
    (split : W.Split P i) (ports : Oracle.Ports q i) (tags : W.Tagged q)
    (all : ∀ j, j ∈ B.keys) (marks : Wiring.Marks P i) (small : Small i)
    {eligible : Finset J}
    (unfrozen : Wiring.Unfrozen B (a.withPrices ns) eligible ((W.view P).additional i eligible)) :
    ∃ fees, a.prices = some fees := by
  apply Placement.finite
  intro r hr
  obtain ⟨j,x,lens,base,eqU,eqV⟩ := source _ hr
  obtain ⟨n,e,_⟩ := split.fee ports tags all marks small unfrozen lens
  exact ⟨n,by rw [LensRef.ideal,base,eqU,eqV]; exact e⟩

end SPQR.Mixed
end ConvexOrthogonal
