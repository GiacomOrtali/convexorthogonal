import ConvexOrthogonal.SeriesParallel.Frame
import ConvexOrthogonal.SeriesParallel.EmbeddingInput

/-! §2 le:spqr. External rotation theorem, specialized to a supplied
series-parallel decomposition with real-edge Q leaves and ternary S nodes.
Only the direction from a planar embedding to choices of P orders is used.

* ref12 P. Angelini, T. Bläsius, I. Rutter, Testing Mutual Duality of
  Planar Graphs, IJCGA 24(4), 2014, DOI 10.1142/S0218195914600103.
* ref13 C. Gutwenger, P. Mutzel, A Linear Time Implementation of SPQR-Trees,
  GD 2000, LNCS 1984, 2001, DOI 10.1007/3-540-44541-2_8.

The outside real dart is placed first in each of the two pole rotations.
Reading an S skeleton concatenates the two incident vertex blocks. Reading
a P skeleton places the chosen blocks in opposite order at its two poles.
This predicate concerns only cyclic orders of original darts. It does not
assume a decomposition of faces, compatibility of shapes, or the result
of a table computation. The supplied tree must actually be the normalized
SP decomposition of the graph for the quoted theorem to apply. -/
namespace ConvexOrthogonal.External
variable {E : Type} {u v : PoleSpec (Dart E)}

def SPOrders (H : Plane E) (d : Dart E) (t : Plan E u v) : Prop :=
  ∀ G, Plane.Embeds H G → ∃ f, t.orders f ∧ SameRows G.vertices (f.close d)

end ConvexOrthogonal.External
