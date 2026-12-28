import ConvexOrthogonal.PlaneGraphs.RemoveOne
import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-! Standard result used in §§2, 3 and 4 (ref1, Di Battista, Eades,
Tamassia and Tollis, Graph Drawing, Prentice Hall, 1999). In a
biconnected plane graph each face meets each vertex at most once.
Here we need only graphs on at least three vertices. A named spherical
embedding is represented as in External.Whitney. This assertion says
nothing about deleting an edge, joining two faces, or SPQR orders. -/
namespace ConvexOrthogonal.External
open Plane.Outer

def BiconnectedBoundaries (V E : Type) [Fintype V] : Prop :=
  ∀ B : Incidence V E, B.Biconnected → ∀ {G : Plane E}, B.Rows G →
    ∀ l ∈ G.outer :: G.inner, G.SimpleFace l

end ConvexOrthogonal.External
