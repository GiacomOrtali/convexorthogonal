import ConvexOrthogonal.GeneralBiconnected.RAllOrders
import ConvexOrthogonal.GeneralBiconnected.StreamingCache

/-! §5.3 le:compatible-R-oracle. The exact dominance minimum
for any message in the cache over all regular embeddings of
the pertinent graph, including both orientations of the poles.
All three kinds of child gadget have been eliminated from the
right hand side. -/
namespace ConvexOrthogonal.SPQR.Rotations.Setup
open Plane Mixed Direction Table
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V : Type} {K : N → Type} {D : Data N E V} {L : Ports D}
    {H : Plane E} {R : Rotations K D L} {Z : R.Builders}
    {ts : List (Trial D)} {ns : List N} {all : ∀ n, n ∈ ns}
    [DecidableEq (Direction D.tree)] [DecidableEq E] [∀ i, DecidableEq (K i)]
    (z : R.Setup ns all Z H ts) (input : Input H)
    (s : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (i : Wire D)

include z input ok nd full

theorem message (q : State (L i).1 (L i).2) (small : q.ThreeCapState) :
    let I := R.machine Z
    Rows.read (Instructions.read s (I.cache s order) i) q =
      State.dominanceTable (Item.table (R.regions ns all i).items) q := by
  intro I
  have valid : I.program.Valid (R.regions ns all) :=
    fun j => (Program.surface input (z.layout input) ns all j).1
  rw [Machine.cache_eq]
  exact closed_iff.mp (I.program.correct s ok nd full ns all valid i).2 q small

theorem all_orders
    (ext : External.PertinentOrders (specimen (z.invariant input i).2) R ns all i)
    (q : State (L i).1 (L i).2) (small : q.ThreeCapState) :
    let I := R.machine Z
    let B := specimen (z.invariant input i).2
    Rows.read (Instructions.read s (I.cache s order) i) q =
      State.dominanceTable (Item.table (Region.pertinent B).items) q := by
  intro I B
  rw [z.message input s ok nd full i q small,
    External.PertinentOrders.table (z.invariant input i).2 input ext]

theorem answer
    (ext : External.PertinentOrders (specimen (z.invariant input i).2) R ns all i)
    (q : State (L i).1 (L i).2) (small : q.ThreeCapState) (n : ℕ) :
    let I := R.machine Z
    let B := specimen (z.invariant input i).2
    Rows.read (Instructions.read s (I.cache s order) i) q = some n ↔
      (∃ (G : Plane E) (p : PartialShape G) (x : State (L i).1 (L i).2), x.DominatesState q ∧
        Region.pertinent B G p.left p.right ∧ p.HasState x ∧ G.cost p.shape = n) ∧
      ∀ (G : Plane E) (p : PartialShape G) (x : State (L i).1 (L i).2), x.DominatesState q →
        Region.pertinent B G p.left p.right → p.HasState x → n ≤ G.cost p.shape := by
  intro I B
  rw [z.all_orders input s ok nd full i ext q small]
  rw [State.dominanceTable,Item.table,Table.witness]
  constructor
  · rintro ⟨⟨⟨G,p⟩,x,dom,⟨step,state⟩,cost⟩,least⟩
    exact ⟨⟨G,p,x,dom,step,state,cost⟩,fun K r a h g w => least ⟨K,r⟩ a h ⟨g,w⟩⟩
  rintro ⟨⟨G,p,x,dom,step,state,cost⟩,least⟩
  exact ⟨⟨⟨G,p⟩,x,dom,⟨step,state⟩,cost⟩,fun ⟨K,r⟩ a h w => least K r a h w.1 w.2⟩

end ConvexOrthogonal.SPQR.Rotations.Setup
