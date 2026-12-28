import ConvexOrthogonal.GeneralBiconnected.LensOffset
import ConvexOrthogonal.SeriesParallel.SameCut

/-! §5.3. The family of a child in a decomposition has particular
marked poles. The unrestricted family of the lens lemma allows
other markings and other starting points of the rows. It suffices
to cover only the correctly marked rotation systems in each direction. -/
namespace ConvexOrthogonal.Region
open PartialShape Table
variable {E : Type} {P Q : Region E} {u v : PoleSpec (Dart E)}

structure Marking (G : Plane E) (l r : Side E) (u v : PoleSpec (Dart E)) : Prop where
  parts : G.Partitions
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  cut : G.outer = r.darts ++ l.darts
  first : AtPole G r.start u
  second : AtPole G l.start v
  /-- Euler's equality counts actual facial cycles. Empty rows would
  let a rotation of positive genus pass the numerical Euler test. -/
  nonempty : ∀ f ∈ G.inner, f ≠ []

theorem marking {G : Plane E} {p : PartialShape G} {s : State u v} (h : p.HasState s) :
    Marking G p.left p.right u v :=
  ⟨p.partition,p.euler,p.cut,⟨_,h.2.2.2.1.spec.1,s.portU.block_perm⟩,
    ⟨_,h.2.2.2.2.spec.1,s.portV.block_perm⟩,by
      intro f m e
      have rot := (p.internal f m).2.1
      rw [e] at rot
      change (0 : Int) = 4 at rot
      omega⟩

def Includes (P Q : Region E) (u v : PoleSpec (Dart E)) :=
  ∀ G l r, Q G l r → Marking G l r u v → ∃ H, SameCut G H ∧ P H l r

theorem Includes.below (h : Includes P Q u v) (s : State u v) (b : Nat)
    (k : Below (Item.table Q.items s) b) : Below (Item.table P.items s) b := by
  obtain ⟨⟨G,p⟩,⟨hq,hs⟩,le⟩ := exact_below.mp k
  obtain ⟨H,same,inH⟩ := h G _ _ hq (marking hs)
  refine exact_below.mpr ⟨⟨H,same.copy p⟩,⟨inH,same.state hs⟩,?_⟩
  change H.cost p.shape ≤ b
  rw [← same.cost]
  exact le

def EquivalentAt (P Q : Region E) (u v : PoleSpec (Dart E)) :=
  Includes P Q u v ∧ Includes Q P u v

theorem EquivalentAt.table (h : EquivalentAt P Q u v) :
    (Item.table P.items : State u v → Cost) = Item.table Q.items := by
  funext s
  apply Table.ext
  exact fun b => ⟨h.2.below s b,h.1.below s b⟩

end ConvexOrthogonal.Region

namespace ConvexOrthogonal.Lens.Embedding
variable {E : Type}

def systems (B : Plane E) : Region E := fun G l r =>
  Fixed B G ∧ G.FollowsRotation ∧ G.DartConnected ∧ NonChain G ∧ G.RegularBoundary l r

theorem systems_items (B : Plane E) : (systems B).items = family B := rfl
end ConvexOrthogonal.Lens.Embedding
