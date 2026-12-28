import ConvexOrthogonal.GeneralBiconnected.StoredRotations
import ConvexOrthogonal.GeneralBiconnected.StreamingCache

/-!
§5.6 th:general-variable-embedding. Recover from the array that
has already been filled. There is no second execution of the two
passes here. A rigid backtracking step still uses the exhaustive
selection procedure of StoredCatalog. We prove equality of the
entire outcome, not only agreement of the geometric minimum.
-/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Plane.Removal Table Direction Instructions
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

namespace Mixed.Program
variable (I : Program D L) (eq : I.Equalities)
    (geo : ∀ i, (I i).Geometry F (F i))
    (ns : List N) (all : ∀ i, i ∈ ns)
    (slots : Slots D.tree) (order : List (Direction D.tree))
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)
    (tab : Storage (L:=L)) (hc : tab = I.fill slots order)

def finishRef (ts : List (Trial D)) (input : Input H)
    (lay : I.Layout H F A ts) (ext : Orders H A ts) : Outcome H := by
  let price := fun t : Trial D =>
    sparse edgeLookup (project true (Rows.read (Instructions.read slots tab t.wire)))
  have base : best ts price = I.solve slots order ts := by
    unfold price
    rw [hc]
    rfl
  obtain ⟨valid,cover⟩ := covered ns all input lay ext
  cases h : best ts price with
  | none => exact .impossible ((I.solve_infeasible slots ns all input.family valid cover ok nd full).mp
      (base.symm.trans h))
  | some n =>
    exact .optimal n (I.construct eq geo ns all slots order ok nd full tab hc ts input lay h)
      ((I.solve_optimum slots ns all input.family valid cover ok nd full n).mp (base.symm.trans h)).2

theorem finishRef_eq (ts : List (Trial D)) (input : Input H)
    (lay : I.Layout H F A ts) (ext : Orders H A ts) :
    I.finishRef eq geo ns all slots order ok nd full tab hc ts input lay ext =
      I.optimizeRef eq geo ns all slots order ok nd full ts input lay ext := by
  have same := hc.trans (I.refCache_eq eq slots order).symm
  cases same.symm
  rfl

end Mixed.Program

namespace Rotations.Setup
variable {K : N → Type} [∀ i, DecidableEq (K i)] {R : Rotations K D L}
    {ns : List N} {all : ∀ n, n ∈ ns} {Z : R.Builders} {ts : List (Trial D)}
    (z : R.Setup ns all Z H ts) (input : Input H)
    (ext : ∀ t ∈ ts, External.MixedOrders H R ns all t)
    (s : Slots D.tree) (order : List (Direction D.tree))
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)
    (geo : ∀ i, ((R.machine Z).program i).Geometry (R.regions ns all) (R.regions ns all i))
    (tab : Program.Storage (L:=L)) (hc : tab = (R.machine Z).cache s order)

def finish : Outcome H :=
  (R.machine Z).program.finishRef (fun i => ((R.machine Z) i).decisions) geo ns all s order
    ok nd full tab (hc.trans ((R.machine Z).cache_eq s order)) ts input (z.layout input)
      (External.MixedOrders.orders ext)

theorem finish_eq :
    z.finish input ext s order ok nd full geo tab hc =
      z.optimalRef input ext s order ok nd full geo :=
  Program.finishRef_eq ..

theorem finish_value :
    (z.finish input ext s order ok nd full geo tab hc).value =
      (R.machine Z).solve s order ts := by
  rw [z.finish_eq]
  exact z.value input ext s order ok nd full geo

end Rotations.Setup
end ConvexOrthogonal.SPQR
