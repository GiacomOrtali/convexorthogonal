import ConvexOrthogonal.GeneralBiconnected.StoredOriginal
import ConvexOrthogonal.GeneralBiconnected.StoredCatalog

/-! §5.6. A static description of the incidence lists for backtracking.
It contains no representation, no flow and no cost minimiser. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Oracle Recover
variable {N E V J C K : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {P : Region E}
    {q : State u v} {b : Nat} {A : Oracle.Layout C K E} {j : Wire D}

inductive Seed (L : SPQR.Ports D) (A : Oracle.Layout C K E)
    (j : Wire D) (P : Region E) : Component C K E → Type where
  | frozen (k : K) (eq : (A.child k).family = P.items) : Seed L A j P (.frozen k)
  | chain (x : ChainData C E) (G : Plane E) (e : SameCut x.path.graph G)
      (g : P G x.path.left x.path.right) : Seed L A j P (.chain x)
  | lens (x : LensData C E) (l : (L j).1 = x.u) (r : (L j).2 = x.v)
      (same : P.EquivalentAt (Lens.Embedding.systems x.graph) x.u x.v)
      (rep : ∀ i, P.items i → Lens.Embedding.family x.graph i) : Seed L A j P (.lens x)

structure Diagram (L : SPQR.Ports D) (d : Direction D.tree) (A : Oracle.Layout C K E)
    (q : State u v) (F : Wire D → Region E) (P : Region E) where
  J : Type
  eq : DecidableEq J
  step : RStep D d J
  bundle : Bundle J C K E
  wire : Wiring bundle A
  indices : bundle.Indexed A q
  agree : step.Matches wire F
  pin : C → Option Int
  marked : let _ := eq; wire.Matched q pin
  source : ∀ k, Seed L A (step.wire k) (F (step.wire k)) (bundle.model k)
  inside : ∀ G l r, step.region F G l r → P G l r

variable [DecidableEq E] {sub : Inputs L d}

def Seed.supply {m : Component C K E} (a : Seed L A j (F j) m)
    (child : d.Child j.1) (ok : CorrectIn F sub) (resume : Recurse F sub) :
    Component.Supply A (F j) m := by
  cases a with
  | frozen k eq => exact .frozen k eq
  | chain x G e g => exact .chain x G e g
  | lens x l r same rep =>
    let link : Link L d x.u x.v := ⟨j,child,l,r⟩
    have hh : Closed (Item.table (F j).items) (link.fetch sub) := link.correct F ok
    rw [same.table,Lens.Embedding.systems_items] at hh
    exact .lens x ⟨link.fetch sub,link.back resume,rep,closed_iff.mp hh⟩

def Diagram.recover (a : Diagram L d A q F P)
    (ok : CorrectIn F sub) (resume : Recurse F sub)
    (h : A.Indexed q) {r : C → Option Letter} {z : K → Item E} {s : Requests A.child}
    (valid : A.Checks q r (actual z)) (pos : Positioned A.child s)
    (real : Supplies A.child s z) (price : A.realizedCost r z = b) :
    Dominance.Answer P q b := by
  let _ := a.eq
  have loc : A.Local q r z s :=
    ⟨valid.records pos real,(valid.sides h).1,(valid.sides h).2.1⟩
  let out := fun j => Component.emit ((a.source j).supply (a.step.child j) ok resume)
    (a.indices.ready j) loc
  let ans := RStep.assemble out a.indices a.agree a.marked
    h valid pos real price
  exact ⟨ans.actual,ans.dom,ans.built.G,ans.built.p,a.inside _ _ _ ans.built.member,
    ans.built.state,ans.built.cost⟩

namespace Catalog
abbrev Diagrams (M : Catalog L d q) (F : Wire D → Region E) (P : Region E) :=
  ∀ j ∈ M.choices, ∀ fees, (M.atIndex j).prices = some fees →
    Diagram L d ((M.atIndex j).withPrices fees) q F P

def recover (M : Catalog L d q) (eq : M.Equality) (diagrams : M.Diagrams F P)
    (h : M.Fits F P) (sub : Inputs L d) (ok : CorrectIn F sub) (resume : Recurse F sub)
    (e : (M.book sub).value = some b) : Dominance.Answer P q b := by
  let w := M.select eq h sub ok e
  let a := M.atIndex w.index
  let t := fun k => (w.back resume k).actual
  have fits : Oracle.Fits (a.withPrices w.lenses).child t :=
    fun k => (w.stored.fit k).dominates (w.back resume k).dom
  have real : Supplies (a.withPrices w.lenses).child t (w.parts resume) := by
    intro k
    change (a.layout.child k).family (w.parts resume k) ∧ _
    rw [(h.link w.index w.used).1 k]
    exact ⟨(w.back resume k).built.member,(w.back resume k).built.state⟩
  have dec := w.decoded h resume
  exact (diagrams w.index w.used w.lenses w.fees).recover ok resume (a.index w.lenses)
    dec.1 fits.positioned real dec.2
end Catalog
end ConvexOrthogonal.SPQR.Mixed
