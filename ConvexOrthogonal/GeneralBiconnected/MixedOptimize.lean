import ConvexOrthogonal.GeneralBiconnected.DominanceRigid
import ConvexOrthogonal.GeneralBiconnected.DominanceClosure
import ConvexOrthogonal.GeneralBiconnected.MixedEmbedding
import ConvexOrthogonal.SeriesParallel.Optimize

/-! §5.6 th:general-variable-embedding. Reconstruction from the
shared dominance cache, with a noncomputable minimum-flow selection
and simultaneous assembly at R nodes. Compare the executable
exact-table solver of §4.5 in SeriesParallel.Optimize. -/
namespace ConvexOrthogonal.SPQR.Mixed.Program
open Recover Plane Plane.Removal Table Direction Instructions
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} [DecidableEq (Direction D.tree)]
    [DecidableEq E] (I : Program D L) (ns : List N) (all : ∀ i, i ∈ ns)
    (slots : Slots D.tree) (order : List (Direction D.tree))
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)

noncomputable def retrace (valid : I.Valid F) (i : Wire D) :
    Dominance.Read (F i) (Rows.read (I.result slots order i)) := by
  rw [I.result_eq slots ok nd full]
  have facts := I.correct slots ok nd full ns all valid
  apply (I i).replay (valid i) (fun j _ => (facts j).1) (fun j _ => (facts j).2)
  intro j hj
  exact retrace valid j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

noncomputable def reconstruct (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H F A ts)
    {n : Nat} (h : I.solve slots order ts = some n) : Solution H n := by
  let cache := I.fill slots order
  let t := argmin ts (fun t =>
    sparse edgeLookup (project true (Rows.read (Instructions.read slots cache t.wire)))) h
  have valid : I.Valid F := fun j => (surface input lay ns all j).1
  let back := I.retrace ns all slots order ok nd full valid t.val.wire
  exact t.val.reconstruct input (surface input lay ns all t.val.wire).2
    (lay.root _ t.property.1) _ back t.property.2

noncomputable def optimize (ts : List (Trial D)) (input : Input H)
    (lay : I.Layout H F A ts) (ext : Orders H A ts) : Outcome H := by
  obtain ⟨valid,cover⟩ := covered ns all input lay ext
  cases h : I.solve slots order ts with
  | none => exact .impossible ((I.solve_infeasible slots ns all input.family valid cover ok nd full).mp h)
  | some n =>
    exact .optimal n (I.reconstruct ns all slots order ok nd full ts input lay h)
      ((I.solve_optimum slots ns all input.family valid cover ok nd full n).mp h).2

include ok nd full in
theorem optimum (ts : List (Trial D)) (input : Input H)
    (lay : I.Layout H F A ts) (ext : Orders H A ts) :
    (I.optimize ns all slots order ok nd full ts input lay ext).value = familyCost (Embeds H) := by
  generalize I.optimize ns all slots order ok nd full ts input lay ext = out
  cases out with
  | impossible h =>
    symm
    rw [familyCost,Outcome.value,minimum_none]
    exact fun ⟨_,G,p,s,hs,_⟩ => h ⟨G,p,s,hs⟩
  | optimal n x least =>
    symm
    rw [familyCost,Outcome.value,minimum_some]
    exact ⟨⟨x.graph,x.embeds,x.shape,x.convex,x.cost⟩,by
      rintro _ ⟨G,p,s,hs,rfl⟩
      exact least _ p _ hs⟩

end ConvexOrthogonal.SPQR.Mixed.Program
