import ConvexOrthogonal.GeneralBiconnected.CutDecomposition

/-! §§5.3–5.6. Retain the source cut in the construction of
the R orders. It determines both faces required for placing a kit
on a fixed board, independently of any incoming table. -/
namespace ConvexOrthogonal.SPQR
open Plane
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    {B : Skeletons D ds} {L : Ports D} {i : Wire D}

def LocalOrder.Origin (B : Skeletons D ds) (i : Wire D)
    (p : LocalOrder (B.Children i.1.src) L i.1 (L i).1 (L i).2) : Prop :=
  match p with
  | .basic _ => True
  | .rigid m => ∃ a, ∃ o : B.Opened i.1 a, m = o.mirrors (fun _ => false) ∧
      home D (Dart.twin (i.1,a)) = D.endAt i.1 i.2 ∧ home D (i.1,a) = D.endAt i.1 (!i.2)

namespace Cuts
attribute [local instance] RigidInput.finite
variable (c : Cuts D H) (h : Decomposition D ds) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (simple : ∀ U : Type, ∀ [Fintype U], External.BiconnectedBoundaries U (Direction D.tree))
include c h deg rigid simple

theorem sourced (j : Wire D) :
    ∃ p : LocalOrder (B.Children j.1.src) c.ports j.1 (c.ports j).1 (c.ports j).2,
      p.Incidences H (B.graph j.1.src) ∧ LocalOrder.Origin (L:=c.ports) B j p := by
  by_cases k : D.kind j.1.src = .R
  · obtain ⟨r⟩ := rigid _ k
    obtain ⟨y,u,v⟩ := c.turned j.1 j.2
    obtain ⟨o⟩ := B.opened h.complete j.1 r.rows r.tri (simple _) k (!y)
    have atU : home D (Dart.twin (j.1,!y)) = D.endAt j.1 j.2 := by
      change D.endAt j.1.flip (!(!y)) = _
      rw [Bool.not_not,u]
    have g := labelled r.rows r.name r.ends
    have wire := c.wired o.star ⟨g.rows⟩ o.names j.2 atU v
    exact ⟨.rigid (o.mirrors fun _ => false),⟨wire,fun b => ⟨o.faces _ b⟩⟩,_,o,rfl,atU,v⟩
  obtain ⟨g,w⟩ := c.gate (c.node h deg j k)
  exact ⟨.basic g,w,True.intro⟩

theorem generated :
    ∃ (R : Rotations B.Children D c.ports) (ts : List (Trial D)),
      (∀ j, (R j).Incidences H (B.graph j.1.src)) ∧
      (∀ j, LocalOrder.Origin (L:=c.ports) B j (R j)) ∧
      ts.map Trial.dart = darts H.edges ∧ ∀ t ∈ ts, (t.root c.ports).At H := by
  choose R valid origin using c.sourced h deg rigid simple
  obtain ⟨ts,dart,root⟩ := c.trials h.nonempty
  exact ⟨R,ts,valid,origin,dart,root⟩

end Cuts
end ConvexOrthogonal.SPQR
