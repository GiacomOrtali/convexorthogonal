import ConvexOrthogonal.SeriesParallel.ParallelCutRotation
import ConvexOrthogonal.SeriesParallel.TripleCut

/-! §4.3, le:26. Preservation of the rotation rule on three parallel
branches via their two incidence-level joins, with no shape assignments. -/

namespace ConvexOrthogonal.Triple
variable {E : Type} {G H I : Plane E}

theorem Cut.follows (c : Cut G H I) (ha : G.FollowsRotation)
    (hb : H.FollowsRotation) (hc : I.FollowsRotation) :
    c.graph.FollowsRotation :=
  c.second.follows (c.first.follows ha hb) hc

end ConvexOrthogonal.Triple
