import ConvexOrthogonal.GeneralBiconnected.MixedLocal
import ConvexOrthogonal.GeneralBiconnected.MixedOracle
import ConvexOrthogonal.SeriesParallel.ArraySolver

/-! §5.6. Two sweeps on a tree with all four node types. We prove
the closed-table invariant simultaneously with the side invariant.
The hypotheses on a rigid node concern only the geometry of the
listed arrangements. No hypothesis is made about any stored value. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {P : Region E}

inductive Op (L : Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E)) : Type 1
  | basic (g : Gate D L d u v)
  | rigid (k : D.kind d.src = .R) (R : Rigid L d u v)

abbrev Program (D : Data N E V) (L : Ports D) :=
  (i : Wire D) → Op L i.1 (L i).1 (L i).2

def Op.Valid (a : Op L d u v) (F : Wire D → Region E) (P : Region E) : Prop :=
  match a with
  | .basic g => P = g.region F
  | .rigid _ R => SideData D d u v P ∧ ∀ q h, (R q h).Fits F P

def Program.Valid (I : Program D L) (F : Wire D → Region E) :=
  ∀ i, (I i).Valid F (F i)

variable [DecidableEq E]

noncomputable def Op.step (a : Op L d u v) (sub : Inputs L d) : Rows u v :=
  match a with
  | .basic g => g.step true sub
  | .rigid _ R => Rigid.compute R sub

theorem Op.correct {a : Op L d u v} (h : a.Valid F P) {sub : Inputs L d}
    (ih : ∀ j hj, DataFor L F j ∧ Closed (Item.table (F j).items) (Rows.read (sub j hj))) :
    SideData D d u v P ∧ Closed (Item.table P.items) (Rows.read (a.step sub)) := by
  cases a with
  | basic g =>
    change P = g.region F at h
    subst P
    exact ⟨g.side (fun j hj => (ih j hj).1),
      g.closed (fun j hj => (ih j hj).1) sub (fun j hj => (ih j hj).2)⟩
  | rigid k R =>
    simp only [Valid] at h
    exact ⟨h.1,Rigid.closed R h.2 (fun j hj => (ih j hj).2)⟩

namespace Program
variable [DecidableEq (Direction D.tree)] (I : Program D L)

noncomputable def rule : Rule D.tree (Message L) :=
  fun d incoming =>
    let read : Inputs L d := fun j h => Instructions.fetch (incoming j.1 h) j
    ⟨d,(I (d,false)).step read,(I (d,true)).step read⟩

variable (s : Slots D.tree) (order : List (Direction D.tree))

noncomputable def fill := s.execute I.rule (fun d => ⟨d,[],[]⟩) order

noncomputable def result (i : Wire D) : Entry L i := Instructions.read s (I.fill s order) i

variable {order} (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
include ok nd full

theorem result_eq (i : Wire D) :
    I.result s order i = (I i).step (fun j _ => I.result s order j) := by
  have fix := all_messages I.rule (fun d => ⟨d,[],[]⟩) order ok nd full i.1
  unfold result Instructions.read fill
  simp only [Slots.execute_eq]
  conv => lhs; arg 1; rw [fix]
  rcases i with ⟨d,_|_⟩ <;> simp only [rule,Instructions.fetch,↓reduceDIte]

theorem correct (ns : List N) (all : ∀ n, n ∈ ns) (valid : I.Valid F) (i : Wire D) :
    DataFor L F i ∧ Closed (Item.table (F i).items) (Rows.read (I.result s order i)) := by
  rw [I.result_eq s ok nd full]
  apply Op.correct (valid i)
  intro j hj
  exact correct ns all valid j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

end Program
end ConvexOrthogonal.SPQR.Mixed
