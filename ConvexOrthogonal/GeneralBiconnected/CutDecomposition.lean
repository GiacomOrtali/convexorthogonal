import ConvexOrthogonal.GeneralBiconnected.CutBundle
import ConvexOrthogonal.GeneralBiconnected.CutCycle
import ConvexOrthogonal.GeneralBiconnected.CutProgram

/-! §§2, 4 and 5.6. A normalized decomposition with triangular
S nodes. Build the interface specifications, incidences, orders,
and root trials from one record per skeleton. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}

structure Decomposition (D : Data N E V) [DecidableEq N] [DecidableEq (Direction D.tree)]
    (ds : List (Direction D.tree)) : Prop where
  normal : Normalized D ds
  complete : ∀ i, i ∈ ds
  nonempty : Nonempty (Direction D.tree)
  cycles : ∀ n, D.kind n = .S → Nonempty (Cycle3 D n)
  bundles : ∀ n, D.kind n = .P → BundleAt D n

variable (c : Cuts D H) (h : Decomposition D ds) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
include c h deg

theorem node (j : Wire D) (nr : D.kind j.1.src ≠ .R) : Basic D j := by
  cases k : D.kind j.1.src with
  | Q => exact .leaf k
  | S =>
    obtain ⟨cycle⟩ := h.cycles _ k
    exact cycle.basic c k
  | P => exact c.parallel deg h.normal h.complete (h.bundles _ k) k
  | R => contradiction

theorem sp (nr : ∀ i, D.kind i ≠ .R) :
    ∃ (I : Instructions D c.ports) (ts : List (Trial D)), I.Layout H ts :=
  c.layout h.nonempty (fun j => c.node h deg j (nr _))

variable {B : Skeletons D ds}
    (rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (simple : ∀ U : Type, ∀ [Fintype U], External.BiconnectedBoundaries U (Direction D.tree))
include rigid simple

theorem mixed :
    ∃ (R : Rotations B.Children D c.ports) (ts : List (Trial D)),
      (∀ j, (R j).Incidences H (B.graph j.1.src)) ∧
      ts.map Trial.dart = darts H.edges ∧ ∀ t ∈ ts, (t.root c.ports).At H :=
  c.program h.complete simple (c.node h deg) rigid h.nonempty

theorem with_models [DecidableEq E] (ns : List N) (all : ∀ n, n ∈ ns) :
    ∃ (R : Rotations B.Children D c.ports) (ts : List (Trial D)),
      (∀ j, (R j).Incidences H (B.graph j.1.src)) ∧
      ts.map Trial.dart = darts H.edges ∧
      ∀ Z : R.Builders, (∀ i, (R i).Models (Z i) R ns all) → R.Assembled ns all Z H ts := by
  obtain ⟨R,ts,inc,dart,root⟩ := c.mixed h deg rigid simple
  exact ⟨R,ts,inc,dart,fun Z models =>
    (c.supplied inc dart root Z models).assembled c.input⟩

end ConvexOrthogonal.SPQR.Cuts
