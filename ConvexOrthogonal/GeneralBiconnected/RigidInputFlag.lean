import ConvexOrthogonal.GeneralBiconnected.RigidFlagScan
import ConvexOrthogonal.GeneralBiconnected.CutProgram

/-! §§2, 5.3 and 5.6. For a program produced from cut data, the
surface invariant and the chain tests do not depend on the templates.
The only remaining rigid builder input is a map returning kits. -/
namespace ConvexOrthogonal.SPQR
open Mixed
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {K : N → Type} {H : Plane E}
  {R : Rotations K D L} {ns : List N} {all : ∀ n, n ∈ ns}
  {W : N → Plane (Direction D.tree)}

namespace LocalOrder

theorem Incidences.surface {p : LocalOrder J L d u v} {S : Plane (Direction D.tree)}
    (geometry : p.Incidences H S) (input : H.Input)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    {sub : Wire D → View E} (ih : ∀ i : Wire D, d.Child i.1 →
      Situated H L (fun j => (sub j).region) (fun j => (sub j).frames) i) :
    Surface H D d u v (p.view sub).region (p.view sub).frames := by
  cases p with
  | basic g => exact g.surface geometry input.part poles uv ih
  | rigid _ => exact geometry.1.surface ih

def Kits : LocalOrder J L d u v → Type 1
  | .basic _ => ULift.{1} Unit
  | .rigid _ => ∀ q : State u v, q.ThreeCapState → Bool → Finset J → Option (Kit J L d q)

variable [DecidableEq E]

def assemble (p : LocalOrder J L d u v) (a : p.Kits) (H : Plane E)
    (marks : Direction D.tree → E → Bool) : p.Builder :=
  match p with
  | .basic _ => a
  | .rigid m => Templates.withMarks ⟨fun _ _ => false,a⟩ H m marks

variable [DecidableEq J]

def Materials (p : LocalOrder J L d u v) (a : p.Kits) (H : Plane E)
    (marks : Direction D.tree → E → Bool) (R : Rotations K D L)
    (ns : List N) (all : ∀ n, n ∈ ns) : Prop :=
  match p with
  | .basic _ => True
  | .rigid m => ∀ q h, (Templates.scan
      (Templates.withMarks (L:=L) (u:=u) (v:=v) ⟨fun _ _ => false,a⟩ H m marks) m q h).Materials R ns all

theorem Materials.models {p : LocalOrder J L d u v} {a : p.Kits}
    {marks : Direction D.tree → E → Bool} (material : p.Materials a H marks R ns all)
    (input : H.Input) (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L (R.regions ns all) (R.frames ns all) i) :
    p.Models (p.assemble a H marks) R ns all := by
  cases p with
  | basic _ => trivial
  | rigid m =>
    intro q h
    exact (material q h).supplied input edges
      (Templates.marks_eq (L:=L) (u:=u) (v:=v) ⟨fun _ _ => false,a⟩ m marks h) ih

end LocalOrder

namespace Rotations

theorem situated (input : H.Input) (poles : ∀ i, Named H (L i).1 (L i).2)
    (inc : ∀ j, (R j).Incidences H (W j.1.src)) (ns : List N)
    (all : ∀ n, n ∈ ns) (i : Wire D) : Situated H L (R.regions ns all) (R.frames ns all) i := by
  have ih : ∀ j : Wire D, i.1.Child j.1 → Situated H L (R.regions ns all) (R.frames ns all) j :=
    fun j hj => situated input poles inc ns all j
  have here := (inc i).surface input poles (poles i) (sub := R.views ns all) ih
  rw [← R.equation ns all i] at here
  exact here
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

abbrev Kits (R : Rotations K D L) := ∀ j, (R j).Kits

def builders [DecidableEq E] (R : Rotations K D L) (a : R.Kits) (H : Plane E)
    (marks : Direction D.tree → E → Bool) : R.Builders :=
  fun i => (R i).assemble (a i) H marks

end Rotations

namespace Cuts
variable [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
  {ds : List (Direction D.tree)} {B : Skeletons D ds} {c : Cuts D H}
  {X : Rotations B.Children D c.ports} {ts : List (Trial D)}

theorem supplied_of_kits (inc : ∀ j, (X j).Incidences H (B.graph j.1.src))
    (dart : ts.map Trial.dart = Plane.darts H.edges) (root : ∀ t ∈ ts, (t.root c.ports).At H)
    (marks : Direction D.tree → E → Bool)
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (a : X.Kits) (material : ∀ i, (X i).Materials (a i) H marks X ns all) :
    X.Supplied ns all (X.builders a H marks) H ts := by
  apply c.supplied inc dart root
  exact fun i => (material i).models c.input edges
    (fun j _ => Rotations.situated c.input c.all_named inc ns all j)

end Cuts
end ConvexOrthogonal.SPQR
