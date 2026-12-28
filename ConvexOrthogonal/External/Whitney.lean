import ConvexOrthogonal.PlaneGraphs.Underlying
import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-!
# External facts on spherical embeddings used in §3.4, co:14

The parameter `planar` is interpreted as realizability of the given cyclic
neighbour lists on an oriented sphere. `Whitney` concerns simple graphs
only. See H. Whitney, *Congruent graphs and the connectivity of graphs*,
American Journal of Mathematics 54 (1932), 150–168, and the rotation-system
form in ref1, G. Di Battista, P. Eades, R. Tamassia, I. G. Tollis,
*Graph Drawing*, Prentice Hall (1999).

The two accompanying facts are standard properties of plane embeddings
(also ref1). A connected cellular rotation system of Euler characteristic
two is spherical. Deleting all but one copy of each edge restricts local
cyclic orders, producing a planar embedding of the simple graph. Facial
boundaries in a biconnected plane graph are simple, including a possible
two-edge face of a multigraph. Here these facts are used only in the
triconnected case. There is no assumption about the positions of parallel
copies, their order or any relabelling of them.
-/
namespace ConvexOrthogonal.External
open Plane.Outer
variable {V E : Type} [Fintype V] (B : Incidence V E) (planar : (V → List V) → Prop)

def Whitney : Prop :=
  B.Triconnected → ∀ r s : V → List V,
    (∀ v, (r v).Nodup) → (∀ v w, w ∈ r v ↔ B.Adj v w) → planar r →
    (∀ v, (s v).Nodup) → (∀ v w, w ∈ s v ↔ B.Adj v w) → planar s →
    ∃ b, ∀ v, (order b (r v)).IsRotated (s v)

def DeleteCopies [DecidableEq E] : Prop :=
  B.Triconnected → ∀ {G : Plane E} (R : B.Rows G) (k : B.Selector), planar (k.simple R)

def FaceBoundaries : Prop :=
  B.Triconnected → ∀ {G : Plane E}, B.Rows G → ∀ l ∈ G.outer :: G.inner, G.SimpleFace l

end ConvexOrthogonal.External
