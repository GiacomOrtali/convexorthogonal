import ConvexOrthogonal.Conclusions.InnerPlanarity
import ConvexOrthogonal.Conclusions.InnerSize
import ConvexOrthogonal.PlaneGraphs.Loopless

/-!
# A fractional solver for internal convexity (§6)

The actual planar contracted network is augmented along its own
spanning tree. Rounding is performed on that instance. As in §3,
subdivision is available if a solver requires a simple graph.
-/
namespace ConvexOrthogonal
open Flow
variable {E : Type} [DecidableEq E] {G : Plane E}

namespace Plane
open Layout.Index

theorem inner_loopless (I : G.subdivision.Indices) : I.innerNet.Loopless := by
  intro a
  obtain ⟨eq,eq'⟩ := InnerDart.half_eq I a
  rw [← eq,← eq']
  cases InnerDart.half I a with
  | fromV c =>
    simp only [InnerDart.tail,InnerDart.across,corner,identify]
    split <;> exact Sum.inl_ne_inr
  | toV c =>
    simp only [InnerDart.tail,InnerDart.across,corner,identify]
    split <;> exact Sum.inr_ne_inl
  | toF c => simp [InnerDart.tail,InnerDart.across,corner,collector]
  | fromF c => simp [InnerDart.tail,InnerDart.across,corner,collector]
  | along c | against c =>
    have ne : I.innerNext c ≠ c := by
      intro he
      have step : I.next c.val = c.val := congrArg Subtype.val he
      have prev : I.next.symm c.val = c.val := (Equiv.symm_apply_eq _).mpr step.symm
      exact network_loopless I (.inr (.inr (.inl c.val)))
        (by simp [net,Network.combine,oriented,link,prev])
    simp [InnerDart.tail,InnerDart.across,corner,ne,Ne.symm ne]

theorem inner_augmented_simple (I : G.subdivision.Indices) {r}
    (T : I.innerNet.Spanning r) (M : ℝ) :
    (I.innerNet.combine (T.artificial M)).subdivide.Simple :=
  ((inner_loopless I).augment T M).simple

theorem th_internal_fractional (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.innerNet.Spanning (innerRoot I),
      let H := T.artificial (I.innerNet.gamma I.innerCap + 1)
      let N := I.innerNet.combine H
      let B := Network.excess I.innerSupply
      let u := Sum.elim I.innerCap (fun _ => B)
      N.Spherical ∧ (∃ r, N.RealOptimal u I.innerSupply r) ∧
      ∀ r, N.RealOptimal u I.innerSupply r →
        ∃ f g, Network.Rounded r (Sum.elim f g) ∧ I.innerNet.AugOptimal H I.innerCap B I.innerSupply f g ∧
          (((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a false ∧ G.Convex (G.decode a) false ∧
            N.value r = (G.cost (G.decode a) : ℝ) ∧
            ∀ s, G.Convex s false → G.cost (G.decode a) ≤ G.cost s) ∨
          ((∃ e, g e ≠ 0) ∧ ¬∃ s, G.Convex s false)) := by
  obtain ⟨I,T,⟨f,g,opt⟩,decideFlow⟩ := th_internal_tree part rot conn faces_ne degree orient euler
  have plane := inner_spherical I part rot conn faces_ne degree orient euler
  refine ⟨I,T,plane.augment T _,⟨_,opt.combined⟩,?_⟩
  intro r hr
  obtain ⟨a,b,rd,best,val⟩ := hr.round_augmentation
  refine ⟨a,b,rd,best,?_⟩
  rcases decideFlow a b best with ⟨zero,w,hw,hc,eq,hmin⟩ | hit
  · refine .inl ⟨zero,w,hw,hc,?_,hmin⟩
    rw [val,eq]
    simp [Network.value,lift,zero]
  · exact .inr hit

end Plane

namespace External

theorem th_internal_fractional {D : Type} {M : Geometry E D}
    (ht : Tamassia G M) (hc : PolygonCriterion G M)
    (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.innerNet.Spanning (Plane.innerRoot I),
      let H := T.artificial (I.innerNet.gamma I.innerCap + 1)
      let N := I.innerNet.combine H
      let B := Network.excess I.innerSupply
      let u := Sum.elim I.innerCap (fun _ => B)
      N.Spherical ∧ (∃ r, N.RealOptimal u I.innerSupply r) ∧
      ∀ r, N.RealOptimal u I.innerSupply r →
        ∃ f g, Network.Rounded r (Sum.elim f g) ∧ I.innerNet.AugOptimal H I.innerCap B I.innerSupply f g ∧
          (((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a false ∧ Representation G M (G.decode a) false ∧
            N.value r = (G.cost (G.decode a) : ℝ) ∧
            ∀ s, Representation G M s false → G.cost (G.decode a) ≤ G.cost s) ∨
          ((∃ e, g e ≠ 0) ∧ ¬∃ s, Representation G M s false)) := by
  simp only [criteria ht hc]
  exact Plane.th_internal_fractional part rot conn faces_ne degree orient euler

end External
end ConvexOrthogonal
