import ConvexOrthogonal.GeneralBiconnected.RotationViews
import ConvexOrthogonal.GeneralBiconnected.MixedEmbedding

/-! §2 le:spqr. External direction from a planar embedding to choices
of orders at P and reflections at R, for a supplied decomposition.
The choice may depend on the embedding and on the root dart. A binary
refinement of an S node does not add any free rotation parameters.

* ref12 P. Angelini, T. Bläsius, I. Rutter, Testing Mutual Duality of
  Planar Graphs, IJCGA 24(4), 2014, DOI 10.1142/S0218195914600103.
* ref13 C. Gutwenger, P. Mutzel, A Linear Time Implementation of SPQR-Trees,
  GD 2000, LNCS 1984, 2001, DOI 10.1007/3-540-44541-2_8.

The cited result applies when R comes from the SPQR decomposition of H.
The parameter below concerns only cyclic rotations of real darts. It
does not quantify over an arbitrary family of admissible frames or
regions, nor over states, fees, sectors or flows. -/
namespace ConvexOrthogonal.External
open SPQR
variable {N E V : Type} {K : N → Type} {D : Data N E V} {L : Ports D}

def MixedOrders (H : Plane E) (R : Rotations K D L) (ns : List N)
    (all : ∀ n, n ∈ ns) (t : Trial D) :=
  ∀ G, Plane.Embeds H G → ∃ choices : N → Turn,
    SameRows G.vertices ((R.rotate ns all choices t.wire).close t.dart)

theorem MixedOrders.orders {H : Plane E} {R : Rotations K D L} {ns : List N}
    {all : ∀ n, n ∈ ns} {ts : List (Trial D)}
    (ext : ∀ t ∈ ts, MixedOrders H R ns all t) :
    Mixed.Program.Orders H (fun i => (R.views ns all i).frames) ts := by
  intro t ht G hg
  obtain ⟨choices,eq⟩ := ext t ht G hg
  exact ⟨_,R.rotate_mem ns all choices t.wire,eq⟩

end ConvexOrthogonal.External
