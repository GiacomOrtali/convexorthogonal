import ConvexOrthogonal.PlaneGraphs.Circulation
import ConvexOrthogonal.PlaneGraphs.Planarity
import ConvexOrthogonal.PlaneGraphs.TreeDecision

/-!
# A solver returning a fractional optimum (§3.4, `th:1`)

For the planar augmented instance there exists a real optimum. Every
such optimum can be rounded by the circulation construction. The two
outcomes of the decision procedure are then certified for that flow.
-/
namespace ConvexOrthogonal
open Flow

namespace Flow.Network
variable {V A E : Type} [Fintype A] [Fintype E] [DecidableEq V]
variable (N : Network V A)

def RealOptimal (u : A → ℤ) (b : V → ℤ) (r : A → ℝ) :=
  N.RealFeasible u b r ∧ ∀ s, N.RealFeasible u b s → N.value r ≤ N.value s

variable {N} {H : Network V E} {u : A → ℤ} {b : V → ℤ} {B : ℤ}

theorem AugOptimal.combined {f g} (h : N.AugOptimal H u B b f g) :
    (N.combine H).RealOptimal (Sum.elim u (fun _ => B)) b (lift (Sum.elim f g)) := by
  refine ⟨(augmented_iff.mp h.1).real,?_⟩
  intro r hr
  have eq : r = Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  have lifted : lift (Sum.elim f g) = Sum.elim (lift f) (lift g) := by
    funext a
    cases a <;> rfl
  rw [eq] at hr ⊢
  rw [lifted,value_combine,value_combine]
  exact h.2 _ _ (augmented_real_iff.mpr hr)

theorem RealOptimal.round_augmentation [Fintype V] {r}
    (h : (N.combine H).RealOptimal (Sum.elim u (fun _ => B)) b r) :
    ∃ f g, Rounded r (Sum.elim f g) ∧ N.AugOptimal H u B b f g ∧
      (N.combine H).value r = N.value (lift f) + H.value (lift g) := by
  obtain ⟨w,opt,rd,val⟩ := round_optimum h.1 h.2
  have eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  have lifted : lift w = Sum.elim (lift (w ∘ Sum.inl)) (lift (w ∘ Sum.inr)) := by
    funext a
    cases a <;> rfl
  rw [eq] at rd opt
  rw [lifted,value_combine] at val
  exact ⟨_,_,rd,aug_optimal_of_combined opt,val.symm⟩

end Flow.Network

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E}

theorem th_1_fractional (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.net.Spanning G.treeRoot,
      let H := T.artificial (I.net.gamma I.cap + 1)
      let N := I.net.combine H
      let B := Network.excess I.supply
      let u := Sum.elim I.cap (fun _ => B)
      N.Spherical ∧ (∃ r, N.RealOptimal u I.supply r) ∧
      ∀ r, N.RealOptimal u I.supply r →
        ∃ f g, Network.Rounded r (Sum.elim f g) ∧ I.net.AugOptimal H I.cap B I.supply f g ∧
          (((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a ∧ G.Convex (G.decode a) ∧
            N.value r = (G.cost (G.decode a) : ℝ) ∧
            ∀ s, G.Convex s → G.cost (G.decode a) ≤ G.cost s) ∨
          ((∃ e, g e ≠ 0) ∧ ¬∃ s, G.Convex s)) := by
  obtain ⟨I,T,⟨f,g,opt⟩,decideFlow⟩ := th_1_tree part rot conn faces_ne degree orient euler
  refine ⟨I,T,augmented_spherical I part rot conn faces_ne degree orient euler T _,
    ⟨_,opt.combined⟩,?_⟩
  intro r hr
  obtain ⟨a,b,rd,best,val⟩ := hr.round_augmentation
  refine ⟨a,b,rd,best,?_⟩
  rcases decideFlow a b best with ⟨zero,w,hw,hc,eq,hmin⟩ | hit
  · refine .inl ⟨zero,w,hw,hc,?_,hmin⟩
    rw [val,eq]
    simp [Network.value, lift,zero]
  · exact .inr hit

end Plane
end ConvexOrthogonal
