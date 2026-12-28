import ConvexOrthogonal.GeneralBiconnected.CutTriangle
import ConvexOrthogonal.GeneralBiconnected.RigidPoles
import ConvexOrthogonal.GeneralBiconnected.RigidSupplied

/-! §§2, 4 and 5.6. Construct the rotation program of a normalized
decomposition. Geometric data are a pair of labelled endpoints
per tree edge, triangular or parallel incidences, and one embedding
of each rigid skeleton. No gate, table, marked root or union of
blocks is part of the input. This is an existence argument. -/
namespace ConvexOrthogonal.SPQR
open Plane Plane.Outer Mixed
variable {N E V J U : Type} {D : Data N E V} {H : Plane E}
    {L : Ports D} {K : N → Type} {d : Direction D.tree} {u v : PoleSpec (Dart E)}

namespace LocalOrder
def Incidences (p : LocalOrder J L d u v) (H : Plane E)
    (W : Plane (Direction D.tree)) : Prop :=
  match p with
  | .basic g => g.Wired
  | .rigid m => m.family.Wired H L u v ∧
      ∀ b, Nonempty ((Templates.mirror m b).CutFaces W)

variable [DecidableEq E] [DecidableEq J]
def Models (p : LocalOrder J L d u v) (z : p.Builder) (R : Rotations K D L)
    (ns : List N) (all : ∀ i, i ∈ ns) : Prop :=
  match p with
  | .basic _ => True
  | .rigid m => ∀ q h, (Templates.scan z m q h).Supplied R ns all

theorem supplied_of_models {p : LocalOrder J L d u v} {z : p.Builder} {R : Rotations K D L}
    {ns : List N} {all : ∀ i, i ∈ ns} {W : Plane (Direction D.tree)}
    (inc : p.Incidences H W) (models : p.Models z R ns all)
    (poles : ∃ a b, Lens.AtPort D d.src d.dst a u ∧ Lens.AtPort D d.src d.dst b v ∧ a ≠ b) :
    p.Supplied z H R ns all := by
  cases p with
  | basic _ => exact inc
  | rigid _ => exact ⟨poles,inc.1,models⟩
end LocalOrder

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    {B : Skeletons D ds} {i : N}

structure RigidInput (D : Data N E V) [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    (B : Skeletons D ds) (i : N) where
  Vertex : Type
  [finite : Fintype Vertex]
  A : Incidence Vertex (Direction D.tree)
  rows : A.Rows (B.graph i)
  tri : A.Triconnected
  name : Vertex ↪ V
  ends : ∀ x : TokenAt D, x.1 ∈ (B.graph i).edges → name (A.base x) = home D x

attribute [local instance] RigidInput.finite

namespace Cuts
variable (c : Cuts D H) (full : ∀ y, y ∈ ds)
    (simple : ∀ U : Type, ∀ [Fintype U], External.BiconnectedBoundaries U (Direction D.tree))
    (basic : ∀ j : Wire D, D.kind j.1.src ≠ .R → Basic D j)
    (rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (ne : Nonempty (Direction D.tree))

include c full simple basic rigid in
theorem local_order (j : Wire D) :
    ∃ p : LocalOrder (B.Children j.1.src) c.ports j.1 (c.ports j).1 (c.ports j).2,
      p.Incidences H (B.graph j.1.src) := by
  by_cases k : D.kind j.1.src = .R
  · obtain ⟨h⟩ := rigid _ k
    obtain ⟨a,o,wire⟩ := B.attached full h.rows h.tri (simple _) k c
      (labelled h.rows h.name h.ends) j.2
    exact ⟨.rigid (o.mirrors fun _ => false),wire,fun b => ⟨o.faces _ b⟩⟩
  obtain ⟨g,w⟩ := c.gate (basic j k)
  exact ⟨.basic g,w⟩

include c full simple basic rigid ne in
theorem program :
    ∃ (R : Rotations B.Children D c.ports) (ts : List (Trial D)),
      (∀ j, (R j).Incidences H (B.graph j.1.src)) ∧
      ts.map Trial.dart = darts H.edges ∧ ∀ t ∈ ts, (t.root c.ports).At H := by
  choose R valid using c.local_order full simple basic rigid
  obtain ⟨ts,dart,root⟩ := c.trials ne
  exact ⟨R,ts,valid,dart,root⟩

variable [DecidableEq E] {ns : List N} {all : ∀ n, n ∈ ns}
    {R : Rotations B.Children D c.ports} {ts : List (Trial D)}

theorem supplied (valid : ∀ j, (R j).Incidences H (B.graph j.1.src))
    (dart : ts.map Trial.dart = darts H.edges) (root : ∀ t ∈ ts, (t.root c.ports).At H)
    (Z : R.Builders) (models : ∀ i, (R i).Models (Z i) R ns all) :
    R.Supplied ns all Z H ts :=
  ⟨c.all_named,fun i => LocalOrder.supplied_of_models (valid i) (models i)
    ⟨_,_,c.port i.1 i.2,c.port i.1 (!i.2),c.endpoints _ _⟩,dart,root⟩

end Cuts
end ConvexOrthogonal.SPQR
