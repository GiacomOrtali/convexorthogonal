import ConvexOrthogonal.GeneralBiconnected.StoredSelection
import ConvexOrthogonal.GeneralBiconnected.DominanceRigid

/-! §5.6. Recover the chosen arrangement and an actual optimal
flow from the same incoming rows. No choice of a representation
or minimising assignment is required to identify these data. -/
namespace ConvexOrthogonal.SPQR.Mixed.Catalog
open Table Oracle Recover
variable {N E V : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {P : Region E}
    [DecidableEq E] {sub : Inputs L d} {q : State u v} {b : Nat}

structure Winner (M : Catalog L d q) (sub : Inputs L d) (b : Nat) where
  index : M.J
  lenses : List Nat
  used : index ∈ M.choices
  fees : (M.atIndex index).prices = some lenses
  incoming : Correct ((M.atIndex index).make sub lenses).layout.child
    ((M.atIndex index).make sub lenses).messages
  value : ((M.atIndex index).make sub lenses).value = some b
  stored : Stored ((M.atIndex index).withPrices lenses) q b

abbrev Equality (M : Catalog L d q) := ∀ j, DecidableEq (M.atIndex j).cells

def enumerate (M : Catalog L d q) (eq : M.Equality) : M.Engines :=
  fun i => @Engine.enumerate _ (eq i)

def select (M : Catalog L d q) (eq : M.Equality) (h : M.Fits F P)
    (sub : Inputs L d) (ok : CorrectIn F sub) (e : (M.book sub).value = some b) :
    M.Winner sub b := by
  let eng := M.enumerate eq
  let f := fun j : (M.book sub).J => ((M.book sub).atChoice j).run (eng j.1)
  let pick := argmin (M.book sub).choices f ((M.run_eq eng sub).trans e)
  let j : M.J := pick.val.1
  let ns : List Nat := pick.val.2
  let a := M.atIndex j
  have good := (Catalog.mem h ok j ns).mp pick.property.1
  have incoming := Catalog.incoming h ok pick.val pick.property.1
  have val : (a.make sub ns).value = some b :=
    ((a.make sub ns).run_eq (eng j)).symm.trans pick.property.2
  have min : (a.withPrices ns).candidates q = some b := by
    rw [Layout.optimum (a.index ns)]
    exact (Arrangement.correct _ incoming).symm.trans val
  let _ : DecidableEq a.keys := a.eq
  let _ : DecidableEq a.cells := eq j
  exact ⟨j,ns,good.1,good.2,incoming,val,
    Stored.select (a.index ns) (a.make sub ns).messages incoming min⟩

namespace Winner
variable {M : Catalog L d q} (w : M.Winner sub b)

def back (resume : Recurse F sub) :=
  w.stored.resume (fun k => F ((M.atIndex w.index).frozen k).wire)
    w.incoming (fun k => ((M.atIndex w.index).frozen k).back resume)

def parts (resume : Recurse F sub) (i : (M.atIndex w.index).keys) : Item E :=
  ⟨(w.back resume i).built.G,(w.back resume i).built.p⟩

theorem decoded (h : M.Fits F P) (resume : Recurse F sub) :
    let a := M.atIndex w.index
    let A := a.withPrices w.lenses
    A.Checks q w.stored.turns (actual (w.parts resume)) ∧
      A.realizedCost w.stored.turns (w.parts resume) = b := by
  intro a A
  apply w.stored.decoded (z:=w.parts resume) (a.index w.lenses) (t:=fun i => (w.back resume i).actual)
    (fun i => (w.back resume i).dom) _ (fun i => (w.back resume i).built.cost)
  intro i
  have link := (h.link w.index w.used).1 i
  change ((M.atIndex w.index).layout.child i).family (w.parts resume i) ∧ _
  rw [link]
  exact ⟨(w.back resume i).built.member,(w.back resume i).built.state⟩

end Winner
end ConvexOrthogonal.SPQR.Mixed.Catalog
