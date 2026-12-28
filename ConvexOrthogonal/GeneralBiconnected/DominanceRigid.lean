import ConvexOrthogonal.GeneralBiconnected.DominanceFlow
import ConvexOrthogonal.GeneralBiconnected.DominanceGate
import ConvexOrthogonal.GeneralBiconnected.MixedPass

/-! §5.6. Read back through a rigid node. The argument separates
the minimizing flow and the simultaneous gluing (currently classical)
from all decisions on which child entries to consult. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Oracle Recover
variable {N E V : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {P : Region E}
    [DecidableEq E] {sub : Inputs L d}

abbrev Recurse (F : Wire D → Region E) (sub : Inputs L d) :=
  ∀ j h, Dominance.Read (F j) (Rows.read (sub j h))

def Link.back (a : Link L d u v) (resume : Recurse F sub) :
    Dominance.Read (F a.wire) (a.fetch sub) := by
  obtain ⟨j,hj,rfl,rfl⟩ := a
  exact resume j hj

variable {q : State u v} {b : Nat}

noncomputable def Placement.replay (a : Placement L d q) (ns : List Nat)
    (link : a.Linked F) (glue : (a.withPrices ns).Glues q P)
    (ok : Correct (a.make sub ns).layout.child (a.make sub ns).messages)
    (resume : Recurse F sub) (x : Stored (a.withPrices ns) q b) :
    Dominance.Answer P q b :=
  let parts := fun k => F (a.frozen k).wire
  let ans := x.resume parts ok (fun k => (a.frozen k).back resume)
  (x.combine (a.index ns) glue parts link.1 ans).choose

noncomputable def Catalog.replay (M : Catalog L d q) (h : M.Fits F P)
    (ok : CorrectIn F sub) (resume : Recurse F sub) (e : (M.book sub).value = some b) :
    Dominance.Answer P q b := by
  let best := argmin (M.book sub).choices (fun j => ((M.book sub).atChoice j).value) e
  let j : M.J := best.val.1
  let ns : List Nat := best.val.2
  have good := (Catalog.mem h ok j ns).mp best.property.1
  have incoming := Catalog.incoming h ok best.val best.property.1
  have value : ((M.atIndex j).withPrices ns).candidates q = some b := by
    rw [Layout.optimum ((M.atIndex j).index ns)]
    exact (Arrangement.correct _ incoming).symm.trans best.property.2
  exact (M.atIndex j).replay ns (h.link j good.1) (h.glue j good.1 ns good.2)
    incoming resume (Classical.choice (Stored.exists_of_minimum value))

noncomputable def Rigid.replay (R : Rigid L d u v) (h : ∀ s k, (R s k).Fits F P)
    (ok : CorrectIn F sub) (resume : Recurse F sub) :
    Dominance.Read P (Rows.read (Rigid.compute R sub)) := by
  intro s small n e
  rw [Rigid.compute,Oracle.evaluate,Rows.read_write true _ _ (fun _ => small),
    Oracle.extend,dite_eq_left (s.retain_iff.mpr small)] at e
  exact (R s small).replay (h s small) ok resume e

noncomputable def Op.replay (a : Op L d u v) (h : a.Valid F P)
    (side : ∀ j : Wire D, d.Child j.1 → DataFor L F j)
    (ok : CorrectIn F sub) (resume : Recurse F sub) :
    Dominance.Read P (Rows.read (a.step sub)) := by
  cases a with
  | basic g =>
    change P = g.region F at h
    subst P
    exact g.retrieve side sub resume
  | rigid k R =>
    simp only [Valid] at h
    exact Rigid.replay R h.2 ok resume

end ConvexOrthogonal.SPQR.Mixed
