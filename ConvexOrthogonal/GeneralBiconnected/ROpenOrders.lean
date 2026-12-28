import ConvexOrthogonal.GeneralBiconnected.RigidGiven
import ConvexOrthogonal.GeneralBiconnected.CutOrigin

/-! §§2, 5.3. The length requirement for the unpriced corners
follows from triconnectivity before deleting the reference. The
child representatives used at all rigid nodes are obtained from
the same rotation program, without examining its cost tables. -/
namespace ConvexOrthogonal.SPQR
open Mixed Plane Oracle
variable {N E V J S : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {G : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)} {r : G.Removal x} {ns : List N}
    {all : ∀ i, i ∈ ns}

private theorem opening_rows {W : Plane E} (s : Opening W) (h : W.CutSurface)
    (n : RNames W.edges J) : ∀ l ∈ (s.order h n).rotations, 2 ≤ l.length := by
  rw [s.rotations]
  intro l hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  rw [List.length_map]
  exact h.degree v hv

theorem RStar.rows_length (z : RStar D r) (n : RNames r.edges J) (bits : J → Bool)
    (b : Bool) : ∀ l ∈ ((z.mirrors n bits).chosen b).order.rotations, 2 ≤ l.length := by
  cases b
  · exact opening_rows r.front z.cut n
  · exact opening_rows (r.back z.surface.part z.surface.order) z.cut.mirror n

variable [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {ds : List (Direction D.tree)} {B : Skeletons D ds} {c : Cuts D H}
    {R : Rotations B.Children D c.ports} {marks : Direction D.tree → E → Bool}
    (inc : ∀ j, (R j).Incidences H (B.graph j.1.src))

namespace Rotations

def Pertinent (inc : ∀ j, (R j).Incidences H (B.graph j.1.src))
    (ns : List N) (all : ∀ i, i ∈ ns) (marks : Direction D.tree → E → Bool) : Prop :=
  ∀ i : Wire D, D.kind i.1.dst = .R → flagAt H c.ports marks i = true →
    External.PertinentOrders (specimen (situated c.input c.all_named inc ns all i)) R ns all i

variable {inc}
theorem Pertinent.at_opening (orders : Pertinent inc ns all marks)
    (z : RStar D r) (i : Wire D) (ch : x.1.Child i.1) (yes : flagAt H c.ports marks i = true) :
    External.PertinentOrders (specimen (situated c.input c.all_named inc ns all i)) R ns all i :=
  orders i (by rw [ch.1]; exact z.rigid) yes

end Rotations

namespace Skeletons.Opened
open Rotations
variable {inc} {b : Bool} (o : B.Opened d b)
    (label : Labelled D (B.graph d.src)) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (orders : Pertinent inc ns all marks)

noncomputable def batches (before : Bool → B.Children d.src × Bank → S)
    (chain : Bool → B.Children d.src → ChainCells S) (lens : Bool → B.Children d.src → Fin 10 → S) :
    (o.mirrors (fun _ => false)).Offers R ns all S :=
  fun t a => c.offers o.star ⟨label.rows⟩ degree edges (o.mirrors fun _ => false)
    (situated c.input c.all_named inc ns all) (orders.at_opening o.star)
    (before a) (chain a) (lens a) t a

end Skeletons.Opened
end ConvexOrthogonal.SPQR
