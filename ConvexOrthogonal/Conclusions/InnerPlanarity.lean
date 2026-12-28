import ConvexOrthogonal.Conclusions.InnerRotation
import ConvexOrthogonal.PlaneGraphs.Planarity

/-!
# Planarity of the contracted instance (§6)

The internal triangles remain, while each of the former hexagons
loses the memory side incident with the outer face, if any.
The dart involution, vertex and face orbits, support and Euler
characteristic certify the resulting embedding.
-/
namespace ConvexOrthogonal
open Flow
namespace Layout.Index
variable {D V C F : Type} {G : Layout D} {I : G.Index V C F}

namespace Ribbon
variable (R : I.Ribbon)

def innerRegion : I.InnerDart → R.Edge ⊕ I.InnerCorner
  | .fromV c => .inl (R.edge c)
  | .along c => .inl (R.edge c.val)
  | .toV c => .inl (R.edge (R.σ.symm c))
  | .against c | .toF c => .inr c
  | .fromF c => .inr (I.innerNext.symm c)

def innerFirst : R.Edge ⊕ I.InnerCorner → I.InnerDart
  | .inl e => .fromV e.val
  | .inr c => .against c

theorem inner_region_first (x : R.Edge ⊕ I.InnerCorner) :
    R.innerRegion (R.innerFirst x) = x := by
  cases x <;> simp [innerFirst,innerRegion]

theorem inner_region_turn (x : I.InnerDart) :
    R.innerRegion ((R.innerTurn ∘ InnerDart.across) x) = R.innerRegion x := by
  cases x with
  | fromV c =>
    by_cases h : I.ty c = .I
    · simp [innerTurn,InnerDart.across,h,innerRegion]
    · simp [innerTurn,InnerDart.across,h,innerRegion]
      exact R.edge_partner c
  | along c => exact congrArg Sum.inl (R.edge_partner c.val)
  | _ => simp [innerTurn,InnerDart.across,innerRegion]

theorem exterior_half (c : C) :
    Orbit (R.innerTurn ∘ InnerDart.across) (.fromV c) (.fromV (R.partner c)) := by
  let ψ := R.innerTurn ∘ InnerDart.across
  have h : Orbit ψ (.fromV c) (.toV (I.next c)) := by
    by_cases hc : I.ty c = .I
    · have a : Orbit ψ (.fromV c) (.along ⟨c,hc⟩) :=
        Relation.EqvGen.rel _ _ (by simp [ψ,InnerDart.across,innerTurn,hc])
      exact a.trans (Orbit.step (σ := ψ) (.along ⟨c,hc⟩))
    · exact Relation.EqvGen.rel _ _ (by simp [ψ,InnerDart.across,innerTurn,hc])
  exact h.trans (Orbit.step (σ := ψ) (.toV (I.next c)))

theorem exterior_region (c : C) : Orbit (R.innerTurn ∘ InnerDart.across)
    (.fromV c) (R.innerFirst (.inl (R.edge c))) := by
  simp only [innerFirst]
  rcases R.edge_cases c with h | h <;> rw [h]
  · exact .refl _
  · exact R.exterior_half c

theorem inner_along_face (x : I.InnerDart) :
    Orbit (R.innerTurn ∘ InnerDart.across) x (R.innerFirst (R.innerRegion x)) := by
  let ψ := R.innerTurn ∘ InnerDart.across
  cases x with
  | fromV c => exact R.exterior_region c
  | along c =>
    have a : Orbit ψ (.fromV c.val) (.along c) :=
      Relation.EqvGen.rel _ _ (by simp [ψ,InnerDart.across,innerTurn,c.property])
    exact a.symm.trans (R.exterior_region _)
  | toV c => exact (Orbit.step (σ := ψ) (.toV c)).trans (R.exterior_region _)
  | against c => exact .refl _
  | toF c => exact (Orbit.step (σ := ψ) (.against c)).symm
  | fromF c => exact Orbit.step (σ := ψ) (.fromF c)

theorem inner_region_orbit (x y : I.InnerDart) :
    R.innerRegion x = R.innerRegion y ↔ Orbit (R.innerTurn ∘ InnerDart.across) x y := by
  constructor
  · intro h
    have o := R.inner_along_face x
    rw [h] at o
    exact o.trans (R.inner_along_face y).symm
  · exact fun h => h.invariant _ R.inner_region_turn

end Ribbon

namespace InnerDart
variable (I) [DecidableEq C]

def half : I.InnerArc → I.InnerDart
  | ⟨.inl c,_⟩ => .fromV c
  | ⟨.inr (.inl c),_⟩ => .toV c
  | ⟨.inr (.inr (.inl c)),h⟩ => .along (I.innerNext.symm ⟨c,h⟩)
  | ⟨.inr (.inr (.inr c)),h⟩ => .toF ⟨c,h⟩

theorem half_eq (a : I.InnerArc) :
    tail (half I a) = I.innerNet.src a ∧ tail (across (half I a)) = I.innerNet.dst a := by
  obtain ⟨a,h⟩ := a
  rcases a with c | c | c | c
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · change I.ty c = .I at h
    simp [half,tail,across,innerNet,Network.collapse,net,Network.combine,
      oriented,link,h,identify,corner,innerNext]
  · change I.ty c = .I at h
    simp [half,tail,across,innerNet,Network.collapse,net,Network.combine,
      oriented,link,h,identify,corner,collector]

omit [DecidableEq C] in
theorem realizes (x : I.InnerDart) : ∃ a : I.InnerArc, half I a = x ∨ half I a = across x := by
  cases x with
  | fromV c => exact ⟨⟨.inl c,trivial⟩,.inl rfl⟩
  | toV c => exact ⟨⟨.inl c,trivial⟩,.inr rfl⟩
  | along c =>
    exact ⟨⟨.inr (.inr (.inl (I.next c.val))), (I.innerNext c).property⟩,
      .inl (congrArg along (I.innerNext.symm_apply_apply c))⟩
  | against c =>
    exact ⟨⟨.inr (.inr (.inl (I.next c.val))), (I.innerNext c).property⟩,
      .inr (congrArg along (I.innerNext.symm_apply_apply c))⟩
  | toF c => exact ⟨⟨.inr (.inr (.inr c.val)),c.property⟩,.inl rfl⟩
  | fromF c => exact ⟨⟨.inr (.inr (.inr c.val)),c.property⟩,.inr rfl⟩

omit [DecidableEq C] in
theorem inverse (x : I.InnerDart) : across (across x) = x := by cases x <;> rfl

theorem support (x y : I.InnerNode) :
    I.innerNet.Adjacent x y ↔ ∃ d : I.InnerDart, tail d = x ∧ tail (across d) = y := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨u,v⟩ := half_eq I a
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,u,v⟩
    · exact ⟨across (half I a),v,by rw [inverse,u]⟩
  · rintro ⟨d,rfl,rfl⟩
    obtain ⟨a,ha⟩ := realizes I d
    obtain ⟨u,v⟩ := half_eq I a
    rcases ha with e | e
    · rw [e] at u v
      exact ⟨a,.inl ⟨u.symm,v.symm⟩⟩
    · rw [e] at u v
      rw [inverse] at v
      exact ⟨a,.inr ⟨u.symm,v.symm⟩⟩

end InnerDart

variable [DecidableEq C] [Fintype V] [Fintype C] [Fintype F]

noncomputable def Ribbon.innerMap (rot : I.Ribbon)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    I.innerNet.RotationMap I.InnerDart (rot.Edge ⊕ I.InnerCorner) := by
  refine {
    turn := rot.innerTurn
    twin := InnerDart.across
    involutive := InnerDart.inverse I
    no_fixed := by intro x; cases x <;> simp [InnerDart.across]
    tail := InnerDart.tail
    face := rot.innerRegion
    vertices := fun x => ⟨_,rot.inner_tail_start x⟩
    regions := fun x => ⟨_,rot.inner_region_first x⟩
    vertex_orbit := rot.inner_turn_orbit
    face_orbit := rot.inner_region_orbit
    support := InnerDart.support I
    euler := ?_
  }
  rw [InnerDart.count]
  simp only [InnerNode,Node,Fintype.card_sum]
  have := rot.edge_count
  omega

theorem Ribbon.inner_spherical (rot : I.Ribbon) (conn : ∀ x y, I.net.Joined x y)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    I.innerNet.Spherical :=
  ⟨I.inner_connected conn,_,_,_,_,⟨rot.innerMap euler⟩⟩

end Layout.Index

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

theorem inner_spherical (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    I.innerNet.Spherical := by
  have hi := part.incidences degree orient
  obtain ⟨R⟩ := subdivision_ribbon I hi part rot faces_ne
  apply R.inner_spherical (network_connected I hi part rot conn faces_ne)
  have hc := corner_count part
  have hn : G.subdivision.vertices.length =
      G.vertices.length + G.subdivision.virtual.length := by simp [Layout.vertices,subdivision]
  have hf : G.subdivision.faces.length = G.inner.length + 1 := by simp [Layout.faces,subdivision]
  unfold Layout.corners at hc
  simp only [Layout.VertexIx, Layout.FaceIx, Layout.CornerIx, Fintype.card_fin]
  omega

end Plane
end ConvexOrthogonal
