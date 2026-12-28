module

public import ConvexOrthogonal.GeneralBiconnected.Distances

/-!
# Exact shortest paths, interface for §5.4

The paper uses Henzinger, Klein, Rao and Subramanian, *Faster
Shortest-Path Algorithms for Planar Graphs*, JCSS 55 (1997), 3–23,
doi:10.1006/jcss.1997.1493 (`ref18`). The specification below only
asks for the mathematical output on the given network. No implementation
or time bound is asserted here. For a reachable target, a shortest simple
path uses each original arc at most once.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*}

/-- `GeneralBiconnected/Repair.lean` proves this specification without any
external assumption. It mentions neither supplies nor a post-augmentation property. -/
def ShortestPaths (N : Network V A) (u : A → ℤ) : Prop :=
  ∀ (f : A → ℤ) (π : V → ℝ) (s : V), Bounds u f → N.Potential u f π →
    ∃ δ, N.Distances u f π s δ ∧
      ∀ t, N.Reaches u f s t →
        ∃ p, N.Walk u f s t p ∧ N.distance π p = δ t ∧ (p.map Prod.fst).Nodup

end ConvexOrthogonal.Flow.Network
