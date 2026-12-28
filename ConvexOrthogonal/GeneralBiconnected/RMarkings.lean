import ConvexOrthogonal.GeneralBiconnected.RotationMachine
import ConvexOrthogonal.GeneralBiconnected.RLocation

/-! §5.3. Two boundary paths of a rigid reference edge. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {W : Plane (Direction D.tree)}
    {R : RStep D d J} {F : Wire D → Region E}
    {K : Kit J L d q} {X C : Finset J}

namespace Templates
def mirror (m : Mirrors D d J) (b : Bool) := if b then m.back else m.front
end Templates

namespace RStep

structure CutFaces (R : RStep D d J) (W : Plane (Direction D.tree)) where
  side : Bool
  left : List (Dart (Direction D.tree))
  right : List (Dart (Direction D.tree))
  hf : left ∈ W.outer :: W.inner
  hg : right ∈ W.outer :: W.inner
  atLeft : (d,side) ∈ left
  atRight : (d,!side) ∈ right
  separate : (d,side) ∉ right
  pathL : ∀ x ∈ R.order.paths.l :: R.order.paths.ls, (R.wire x.1).1.flip ∈ left.map Prod.fst
  pathR : ∀ x ∈ R.order.paths.r :: R.order.paths.rs, (R.wire x.1).1.flip ∈ right.map Prod.fst

theorem CutFaces.borders (f : R.CutFaces W) : R.Borders W :=
  ⟨⟨f.left,f.hf,List.mem_map_of_mem f.atLeft,f.pathL⟩,
   ⟨f.right,f.hg,List.mem_map_of_mem f.atRight,f.pathR⟩⟩

end RStep

def Rooms (W : Plane (Direction D.tree)) (d : Direction D.tree) :=
  ∀ c, d.Child c → c.flip ∈ W.edges

theorem Skeletons.rooms [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    (B : Skeletons D ds) (full : ∀ i, i ∈ ds) {i : N} (rigid : D.kind i = .R)
    (hd : d ∈ (B.graph i).edges) : Rooms (B.graph i) d := by
  intro c hc
  have source := List.mem_toFinset.mpr hd
  rw [B.labels i rigid] at source
  apply List.mem_toFinset.mp
  rw [B.labels i rigid]
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),hc.1.trans
    (Finset.mem_filter.mp source).2⟩

end ConvexOrthogonal.SPQR
