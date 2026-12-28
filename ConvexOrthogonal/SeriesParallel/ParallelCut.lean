import ConvexOrthogonal.SeriesParallel.SeriesBranch
import ConvexOrthogonal.SeriesParallel.ParallelShape

/-! §4.3, le:25. The two pairs of exposed pole blocks before any
assignment of sectors or bends. The two Series.Branch values cut the
same plane at the two different poles. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H : Plane E}

structure Branch (G : Plane E) where
  left : Side E
  right : Side E
  U : Series.Branch G
  V : Series.Branch G
  startU : U.d = right.start
  startV : V.d = left.start
  leftU : U.left = left
  rightU : U.right = right
  leftV : V.left = left
  rightV : V.right = right
  others : List (List (Dart E))
  split : U.others.Perm ((V.before ++ V.after) :: others)

structure Cut (G H : Plane E) where
  A : Branch G
  B : Branch H

namespace Cut

def graph (c : Cut G H) : Plane E where
  edges := G.edges ++ H.edges
  vertices := (c.B.U.darts ++ c.A.U.darts) :: (c.A.V.darts ++ c.B.V.darts) ::
    (c.A.others ++ c.B.others)
  outer := c.B.right.darts ++ c.A.left.darts
  inner := (c.A.right.darts ++ c.B.left.darts) :: (G.inner ++ H.inner)

def Covers (c : Cut G H) (ua va ub vb u v : PoleSpec (Dart E)) : Prop :=
  c.A.U.darts.Perm ua.inside ∧ (c.B.U.darts ++ u.outside).Perm ua.outside ∧
  c.A.V.darts.Perm va.inside ∧ (c.B.V.darts ++ v.outside).Perm va.outside ∧
  c.B.U.darts.Perm ub.inside ∧ (c.A.U.darts ++ u.outside).Perm ub.outside ∧
  c.B.V.darts.Perm vb.inside ∧ (c.A.V.darts ++ v.outside).Perm vb.outside

structure Sides (c : Cut G H) (z : PartialShape c.graph) : Prop where
  left : z.left = c.A.left
  right : z.right = c.B.right

end Cut
end ConvexOrthogonal.Parallel
