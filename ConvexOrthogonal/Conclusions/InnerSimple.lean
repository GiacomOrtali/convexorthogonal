import ConvexOrthogonal.Conclusions.InnerFractional
import ConvexOrthogonal.PlaneGraphs.SimplePlanarity

/-! §6. The optional simple input remains planar for internal convexity. -/
namespace ConvexOrthogonal
open Flow
namespace Layout.Index
variable {D V C F : Type} {G : Layout D} {I : G.Index V C F}

namespace InnerDart

def tag : I.InnerDart → I.InnerArc
  | .fromV c | .toV c => ⟨.inl c,trivial⟩
  | .along c | .against c => ⟨.inr (.inr (.inl (I.next c.val))), (I.innerNext c).property⟩
  | .toF c | .fromF c => ⟨.inr (.inr (.inr c.val)),c.property⟩

theorem tag_half (x : I.InnerDart) :
    half I (tag x) = x ∨ half I (tag x) = across x := by
  cases x with
  | along c => exact .inl (congrArg along (I.innerNext.symm_apply_apply c))
  | against c => exact .inr (congrArg along (I.innerNext.symm_apply_apply c))
  | _ => first | exact .inl rfl | exact .inr rfl

theorem tag_unique (x y : I.InnerDart) (h : tag x = tag y) : x = y ∨ across x = y := by
  have hx := tag_half x
  rw [h] at hx
  rcases hx with e | e <;> rcases tag_half y with f | f
  · exact .inl (e.symm.trans f)
  · exact .inr (by rw [e.symm.trans f,inverse])
  · exact .inr (e.symm.trans f)
  · exact .inl ((show Function.Involutive (across (I := I)) from inverse I).injective
      (e.symm.trans f))

end InnerDart

variable [DecidableEq C] [Fintype V] [Fintype C] [Fintype F]

noncomputable def Ribbon.innerTags (rot : I.Ribbon)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    (rot.innerMap euler).Tags where
  arc := InnerDart.tag
  paired := by intro x; cases x <;> rfl
  distinct := InnerDart.tag_unique
  ends := by
    intro x
    obtain ⟨u,v⟩ := InnerDart.half_eq I (InnerDart.tag x)
    rcases InnerDart.tag_half x with e | e
    · rw [e] at u v
      exact .inl ⟨u.symm,v.symm⟩
    · rw [e] at u v
      rw [InnerDart.inverse] at v
      exact .inr ⟨u.symm,v.symm⟩

end Layout.Index

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E}

theorem inner_simple_spherical (I : G.subdivision.Indices) (part : G.Partitions)
    (rot : G.FollowsRotation) (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {r} (T : I.innerNet.Spanning r) (M : ℝ) :
    (I.innerNet.combine (T.artificial M)).subdivide.Simple ∧
    (I.innerNet.combine (T.artificial M)).subdivide.Spherical := by
  have hi := part.incidences degree orient
  obtain ⟨R⟩ := subdivision_ribbon I hi part rot faces_ne
  have tags := R.innerTags (subdivision_euler part euler)
  have links := I.inner_connected (network_connected I hi part rot conn faces_ne)
  exact ⟨inner_augmented_simple I T M,tags.augmented_subdivide links T M⟩

end Plane
end ConvexOrthogonal
