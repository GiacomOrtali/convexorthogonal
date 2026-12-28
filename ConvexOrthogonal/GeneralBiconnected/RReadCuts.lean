import ConvexOrthogonal.GeneralBiconnected.RRead
import ConvexOrthogonal.GeneralBiconnected.RFaceTransport

/-!
# §5.4. Obtain both board coordinates from the same labelled deletion

The opened plane and its reflection share the physical edge labels.
The flag in the mirror pair changes the selected reference face
as well as the association of the two banks of each remaining wire.
-/
namespace ConvexOrthogonal.SPQR.Mirrors
open Oracle Plane
variable {N E V J : Type} {D : Data N E V} {G : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)}
    (m : Mirrors D x.1 J) (r : G.Removal x) (h : G.CutSurface)
    (p : r.graph.CutSurface) (n : RNames r.edges J)

def readCuts (m : Mirrors D x.1 J) (r : G.Removal x) (h : G.CutSurface)
    (p : r.graph.CutSurface) (n : RNames r.edges J)
    (front : m.front.order = r.front.order p n)
    (back : m.back.order = (r.back h.part h.order).order p.mirror n)
    (wire : ∀ j, (m.front.wire j).1.flip = n.edge j) :
    ∀ b, (Templates.mirror m b).CutFaces G := by
  intro b
  cases b
  · apply RStep.CutFaces.fromRemoval r m.front h.part n.code
    · exact fun y hy => (wire (n.key y.1)).trans (n.left _ hy)
    · rw [front]; rfl
    · rw [front]; rfl
  · apply RStep.CutFaces.fromMirror r m.back h.part n.code
    · rw [← m.labels]
      exact fun y hy => (wire (n.key y.1)).trans (n.left _ hy)
    · rw [back,← Lens.Mirror.side_darts]; rfl
    · rw [back,← Lens.Mirror.side_darts]; rfl

end ConvexOrthogonal.SPQR.Mirrors
