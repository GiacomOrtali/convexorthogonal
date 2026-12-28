import ConvexOrthogonal.GeneralBiconnected.CutPorts
import ConvexOrthogonal.GeneralBiconnected.RChoose

/-! §§2, 5.3. Give each skeleton edge the orientation of its child
pole pair. The vertex labels of one triconnected embedding identify
the two incident tree sides. Neither the order of the real darts
inside the blocks nor the attachment permutations are supplied. -/
namespace ConvexOrthogonal.SPQR
open Plane Plane.Outer
variable {N E V J U : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {G : Plane (Direction D.tree)}

def home (D : Data N E V) (x : TokenAt D) := D.endAt x.1.flip x.2

structure Labelled (D : Data N E V) (G : Plane (Direction D.tree)) : Prop where
  rows : ∀ l ∈ G.vertices, ∃ v, ∀ x : TokenAt D, x ∈ l ↔ x.1 ∈ G.edges ∧ home D x = v

theorem labelled {A : Incidence U (Direction D.tree)} (R : A.Rows G) (f : U ↪ V)
    (ends : ∀ x : TokenAt D, x.1 ∈ G.edges → f (A.base x) = home D x) :
    Labelled D G := by
  constructor
  intro l hl
  obtain ⟨v,rfl⟩ := R.complete _ hl
  refine ⟨f v,fun x => ?_⟩
  rw [R.occ,R.edges.mem_iff]
  exact and_congr_right (fun m => by rw [← ends x m,f.injective.eq_iff])

namespace Cuts
variable (c : Cuts D H) {x : TokenAt D} {r : G.Removal x} (z : RStar D r)

noncomputable def blocks (c : Cuts D H) (z : RStar D r) (g : Labelled D G) :
    RBlocks D G x.1.src where
  base := home D
  spec a := c.spec a.1.flip a.2
  rigid := z.rigid
  labels := z.labels
  rows := g.rows
  port a ha := by
    rw [← (z.labels _).mp ha]
    exact c.port a.1.flip a.2
  common e he v left right := by
    have inSide := (z.labels e).mp he
    rw [← inSide] at left right
    exact (c.common e.flip v).mp ⟨left,right⟩

theorem wired (c : Cuts D H) (z : RStar D r) (g : Labelled D G)
    (n : RNames r.edges J) (b : Bool)
    (u : home D x.twin = D.endAt x.1 b) (v : home D x = D.endAt x.1 (!b)) :
    (z.mirrors n (fun _ => false)).family.Wired H c.ports
      (c.spec x.1 b) (c.spec x.1 (!b)) := by
  apply z.wired n (fun _ => false) (c.blocks z g) _ c.all_named
  · change Lens.AtPort _ _ _ (home D x.twin) _
    rw [u]
    exact c.port _ _
  · change Lens.AtPort _ _ _ (home D x) _
    rw [v]
    exact c.port _ _
  · change home D x.twin ≠ home D x
    rw [u,v]
    exact c.endpoints x.1 b
  · intro a _
    obtain ⟨e,k⟩ := a
    cases k <;> rfl

end Cuts

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    (B : Skeletons D ds) (full : ∀ i, i ∈ ds) [Fintype U]
    {A : Incidence U (Direction D.tree)} (R : A.Rows (B.graph d.src)) (tri : A.Triconnected)
    (faces : External.BiconnectedBoundaries U (Direction D.tree))
    (rigid : D.kind d.src = .R)

include full R tri faces rigid in
theorem Skeletons.attached (c : Cuts D H) (g : Labelled D (B.graph d.src)) (b : Bool) :
    ∃ (a : Bool) (o : B.Opened d a),
      (o.mirrors fun _ => false).family.Wired H c.ports
        (c.ports (d,b)).1 (c.ports (d,b)).2 := by
  obtain ⟨y,u,v⟩ := c.turned d b
  obtain ⟨o⟩ := B.opened full d R tri faces rigid (!y)
  have atU : home D (Dart.twin (d,!y)) = D.endAt d b := by
    change D.endAt d.flip (!(!y)) = _
    rw [Bool.not_not,u]
  exact ⟨_,o,c.wired o.star ⟨g.rows⟩ o.names b atU v⟩

end ConvexOrthogonal.SPQR
