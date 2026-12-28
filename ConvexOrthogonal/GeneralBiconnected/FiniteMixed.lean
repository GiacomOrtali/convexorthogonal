import ConvexOrthogonal.GeneralBiconnected.FiniteMenu
import ConvexOrthogonal.GeneralBiconnected.MixedEmbedding

/-! §5.6. An executable cost solver for supplied catalogues, including
the general rigid case. The reference engine uses exhaustive search.
No running-time claim for this implementation is made. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Direction Plane Plane.Removal
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

def Op.Engines (a : Op L d u v) : Type :=
  match a with
  | .basic _ => Unit
  | .rigid _ R => Rigid.Engines R

def Op.Equalities (a : Op L d u v) : Type :=
  match a with
  | .basic _ => Unit
  | .rigid _ R => ∀ q h j, DecidableEq ((R q h).atIndex j).cells

def Op.enumerate (a : Op L d u v) : a.Equalities → a.Engines := by
  cases a with
  | basic => exact id
  | rigid _ R =>
    intro eq
    exact fun q h j => @Oracle.Engine.enumerate _ (eq q h j)

variable [DecidableEq E]

def Op.run (a : Op L d u v) (e : a.Engines) (sub : Inputs L d) : Rows u v := by
  cases a with
  | basic g => exact g.step true sub
  | rigid _ R => exact Rigid.run R e sub

theorem Op.run_eq (a : Op L d u v) (e : a.Engines) (sub : Inputs L d) :
    a.run e sub = a.step sub := by
  cases a with
  | basic => rfl
  | rigid _ R => exact Rigid.run_eq R e sub

namespace Program
variable [DecidableEq (Direction D.tree)] (I : Program D L)

abbrev Engines := ∀ i, (I i).Engines
abbrev Equalities := ∀ i, (I i).Equalities

def buildRule (e : I.Engines) : Rule D.tree (Message L) :=
  fun d incoming =>
    let read : Inputs L d := fun j h => Instructions.fetch (incoming j.1 h) j
    ⟨d,(I (d,false)).run (e _) read,(I (d,true)).run (e _) read⟩

theorem buildRule_eq (e : I.Engines) : I.buildRule e = I.rule := by
  funext d incoming
  simp only [buildRule,Op.run_eq,rule]

def run (e : I.Engines) (slots : Slots D.tree) (order : List (Direction D.tree))
    (ts : List (Trial D)) : Cost :=
  let cache := slots.execute (I.buildRule e) (fun d => ⟨d,[],[]⟩) order
  best ts fun t =>
    let rows := Instructions.read slots cache t.wire
    sparse edgeLookup (project true (Rows.read rows))

def reference (eq : I.Equalities) (slots : Slots D.tree) (order : List (Direction D.tree))
    (ts : List (Trial D)) : Cost :=
  I.run (fun i => (I i).enumerate (eq i)) slots order ts

theorem run_eq (e : I.Engines) (slots : Slots D.tree) (order : List (Direction D.tree))
    (ts : List (Trial D)) :
    I.run e slots order ts = I.solve slots order ts := by
  rw [run,buildRule_eq]
  rfl

variable {F : Wire D → Region E} {H : Plane E} {A : Wire D → Frame E → Prop}
    {ts : List (Trial D)} {order : List (Direction D.tree)}
    (ns : List N) (all : ∀ n, n ∈ ns) (input : Input H) (lay : I.Layout H F A ts)
    (orders : Orders H A ts) (slots : Slots D.tree)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
include ns all input lay orders ok nd full

theorem reference_correct (eq : I.Equalities) :
    I.reference eq slots order ts = familyCost (Embeds H) := by
  rw [reference,run_eq,all_embeddings ns all input lay orders slots ok nd full]

theorem reference_optimum (eq : I.Equalities) (k : Nat) :
    I.reference eq slots order ts = some k ↔
      (∃ G, Embeds H G ∧ ∃ s, G.Convex s ∧ G.cost s = k) ∧
        ∀ G, Embeds H G → ∀ s, G.Convex s → k ≤ G.cost s := by
  obtain ⟨valid,cover⟩ := covered ns all input lay orders
  rw [reference,run_eq]
  exact I.solve_optimum slots ns all input.family valid cover ok nd full k

theorem reference_none (eq : I.Equalities) :
    I.reference eq slots order ts = none ↔ ¬∃ G, Embeds H G ∧ ∃ s, G.Convex s := by
  obtain ⟨valid,cover⟩ := covered ns all input lay orders
  rw [reference,run_eq]
  exact I.solve_infeasible slots ns all input.family valid cover ok nd full

end Program
end ConvexOrthogonal.SPQR.Mixed
