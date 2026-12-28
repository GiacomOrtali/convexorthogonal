import ConvexOrthogonal.GeneralBiconnected.StoredDiagram
import ConvexOrthogonal.GeneralBiconnected.FiniteMixed
import ConvexOrthogonal.GeneralBiconnected.MixedOptimize

/-! §5.6 th:general-variable-embedding. Executable reference
backtracking through the shared array, including rigid calls. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Recover Plane Plane.Removal Table Direction Instructions
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {P : Region E}

def Op.Geometry (a : Op L d u v) (F : Wire D → Region E) (P : Region E) : Type 1 :=
  match a with
  | .basic _ => PUnit
  | .rigid _ R => ∀ s h, (R s h).Diagrams F P

variable [DecidableEq E] {sub : Inputs L d}

def Op.regenerate (a : Op L d u v) (eq : a.Equalities) (geo : a.Geometry F P)
    (h : a.Valid F P) (side : ∀ j : Wire D, d.Child j.1 → DataFor L F j)
    (sub : Inputs L d) (ok : CorrectIn F sub) (resume : Recurse F sub) :
    Dominance.Read P (Rows.read (a.step sub)) := by
  cases a with
  | basic g =>
    change P = g.region F at h
    subst P
    exact g.retrieve side sub resume
  | rigid k R =>
    simp only [Valid] at h
    intro s small n e
    change Rows.read (Rigid.compute R sub) s = some n at e
    rw [Rigid.compute,Oracle.evaluate,Rows.read_write true _ _ (fun _ => small),
      Oracle.extend,dite_eq_left (s.retain_iff.mpr small)] at e
    exact (R s small).recover (eq s small) (geo s small) (h.2 s small) sub ok resume e

namespace Program
variable [DecidableEq (Direction D.tree)] (I : Program D L)
    (eq : I.Equalities) (geo : ∀ i, (I i).Geometry F (F i))
    (ns : List N) (all : ∀ i, i ∈ ns)
    (slots : Slots D.tree) (order : List (Direction D.tree))
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)

abbrev Storage := Array (Option (Message L))

def refCache : Storage (L:=L) :=
  slots.execute (I.buildRule (fun i => (I i).enumerate (eq i))) (fun d => ⟨d,[],[]⟩) order

theorem refCache_eq : I.refCache eq slots order = I.fill slots order := by
  rw [refCache,buildRule_eq]; rfl

variable (cache : Storage (L:=L)) (hc : cache = I.fill slots order)

def rebuild (valid : I.Valid F) (i : Wire D) :
    Dominance.Read (F i) (Rows.read (Instructions.read slots cache i)) := by
  let sub : Inputs L i.1 := fun j _ => Instructions.read slots cache j
  have facts := I.correct slots ok nd full ns all valid
  have e : Instructions.read slots cache i = (I i).step sub := by
    unfold sub
    rw [hc]
    exact I.result_eq slots ok nd full i
  have hi : CorrectIn F sub := by
    intro j _
    unfold sub
    rw [hc]
    exact (facts j).2
  rw [e]
  apply (I i).regenerate (eq i) (geo i) (valid i) (fun j _ => (facts j).1) sub hi
  intro j hj
  exact rebuild valid j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

def construct (ts : List (Trial D)) (input : Input H) (lay : I.Layout H F A ts)
    {n : Nat} (h : best ts (fun t =>
      sparse edgeLookup (project true (Rows.read (Instructions.read slots cache t.wire)))) = some n) :
    Solution H n := by
  let t := argmin ts (fun t =>
    sparse edgeLookup (project true (Rows.read (Instructions.read slots cache t.wire)))) h
  have valid : I.Valid F := fun j => (surface input lay ns all j).1
  let back := I.rebuild eq geo ns all slots order ok nd full cache hc valid t.val.wire
  exact t.val.reconstruct input (surface input lay ns all t.val.wire).2
    (lay.root _ t.property.1) _ back t.property.2

def optimizeRef (ts : List (Trial D)) (input : Input H)
    (lay : I.Layout H F A ts) (ext : Orders H A ts) : Outcome H := by
  let tab := I.refCache eq slots order
  let price := fun t : Trial D =>
    sparse edgeLookup (project true (Rows.read (Instructions.read slots tab t.wire)))
  have base : best ts price = I.solve slots order ts :=
    I.run_eq (fun i => (I i).enumerate (eq i)) slots order ts
  obtain ⟨valid,cover⟩ := covered ns all input lay ext
  cases h : best ts price with
  | none => exact .impossible ((I.solve_infeasible slots ns all input.family valid cover ok nd full).mp
      (base.symm.trans h))
  | some n =>
    exact .optimal n (I.construct eq geo ns all slots order ok nd full tab
      (I.refCache_eq eq slots order) ts input lay h)
      ((I.solve_optimum slots ns all input.family valid cover ok nd full n).mp (base.symm.trans h)).2

end Program
end ConvexOrthogonal.SPQR.Mixed
