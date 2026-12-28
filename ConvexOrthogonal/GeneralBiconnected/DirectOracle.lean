import ConvexOrthogonal.GeneralBiconnected.DirectCountTable
import ConvexOrthogonal.GeneralBiconnected.DirectLocation
import ConvexOrthogonal.GeneralBiconnected.RAllValues

/-! §5.3 le:compatible-R-oracle. The cost and the semantic result
are for the same table and the same tuple of incoming child tables.
The constant is uniform over all nodes, pole orders and graphs. -/
namespace ConvexOrthogonal.SPQR.Rotations.Setup
open Plane Mixed Direction Table External
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000

theorem le_compatible_R_oracle {S : Solver} {K : Rounder}
    (hs : VanDenBrand S) (hk : KangPayor K) (extra : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N E V : Type} {D : Data N E V} {L : Ports D} {H : Plane E}
      [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
      {ds : List (Direction D.tree)} (B : Skeletons D ds)
      {R : Rotations B.Children D L} {Z : R.Builders} {ts : List (Trial D)}
      {ns : List N} {all : ∀ n, n ∈ ns}
      (z : R.Setup ns all Z H ts) (input : Input H)
      (s : Slots D.tree) (order : List (Direction D.tree))
      (_ok : order.Pairwise Ready) (_nd : order.Nodup) (_full : ∀ d, d ∈ order)
      (_origin : ∀ i, LocalOrder.Origin (L:=L) B i (R i))
      (i : N) (hi : D.kind i = .R) (d) (hd : d ∈ (B.graph i).edges) (b : Bool),
      let I := R.machine Z
      let P := (I.outgoing B i hi).scripts d hd b
      let sub := I.incoming s order d
      let G := specimen (z.invariant input (d,b)).2
      Scripts.Compact P (B.size i) → PertinentOrders G R ns all (d,b) →
      ∃ t, Independent.rows S K (B.size i) P sub t ∧
        ((t + Scripts.directAttempts P sub * (extra * B.size i) : ℕ) : ℝ) ≤
          C * (B.size i : ℝ)^(4+ε) ∧
        ∀ q, q.ThreeCapState → Rows.read (Scripts.run P sub) q =
          State.dominanceTable (Item.table (Region.pertinent G).items) q := by
  obtain ⟨C,c,run⟩ := Independent.solve_table hs hk extra pos
  refine ⟨C,c,?_⟩
  intro N E V D L H _ _ _ ds B R Z ts ns all z input s order ok nd full origin
    i hi d hd b I P sub G compact ext
  obtain ⟨t,visits,time⟩ := run P sub (B.part i hi)
    (z.direct_located origin i hi d hd b) hd compact
  refine ⟨t,visits,time,?_⟩
  intro q hq
  have eq : Scripts.run P sub = Instructions.read s (I.cache s order) (d,b) :=
    I.rigid_rows B i hi s order ok nd full d hd b
  rw [eq]
  exact z.all_orders input s ok nd full (d,b) ext q hq

end ConvexOrthogonal.SPQR.Rotations.Setup
