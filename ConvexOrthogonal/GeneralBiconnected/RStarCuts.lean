import ConvexOrthogonal.GeneralBiconnected.RReadCuts
import ConvexOrthogonal.GeneralBiconnected.RFromStar

/-!
# §5.4. The actual two cuts of a labelled R-star

Use the opening read by the two-mirror generator. Both the marked
reference darts and the start positions are derived from the removal,
the orientation, and the face lists of the board.
-/
namespace ConvexOrthogonal.SPQR.RStar
open Mixed Oracle Plane
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V J : Type} {D : Data N E V} {G W : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)} {r : G.Removal x}

def cuts (z : RStar D r) (n : RNames r.edges J) (bits : J → Bool) :
    ∀ b, (Templates.mirror (z.mirrors n bits) b).CutFaces G :=
  (z.mirrors n bits).readCuts r z.surface z.cut n rfl rfl (fun _ => rfl)

theorem rooms (z : RStar D r) : Rooms G x.1 :=
  fun _ hc => (z.labels _).mpr hc.1

variable [DecidableEq (Direction D.tree)] {l : List (Dart (Direction D.tree))}
 
def onFace {r : (W.atFace l).Removal x} (z : RStar D r)
    (n : RNames r.edges J) (bits : J → Bool) (hl : l ∈ W.outer :: W.inner) (b : Bool) :
    (Templates.mirror (z.mirrors n bits) b).CutFaces W :=
  (z.cuts n bits b).restoreFace hl

def onTrial {r : (W.trial l).Removal x} (z : RStar D r)
    (n : RNames r.edges J) (bits : J → Bool) (hl : l ∈ W.outer :: W.inner) (b : Bool) :
    (Templates.mirror (z.mirrors n bits) b).CutFaces W :=
  (z.cuts n bits b).restoreTrial hl

end ConvexOrthogonal.SPQR.RStar
