import ConvexOrthogonal.PlaneGraphs.SubdivideMap
import ConvexOrthogonal.PlaneGraphs.Loopless

/-!
# Planar and simple solver input for the fixed embedding (§3.4)

For the network of the paper, name each angular edge of the rotation
system by the forward arc. The reverse and artificial arcs then receive
their own edges by insertion of parallel copies before subdivision.
-/
namespace ConvexOrthogonal
open Flow

namespace Flow.Network.RotationMap.Tags
variable {V A D F : Type} [Fintype V] [Fintype A] [Fintype D] [Fintype F]
  [DecidableEq V] {N : Network V A} {R : N.RotationMap D F} {r : V}

theorem augmented_subdivide (L : R.Tags) (conn : ∀ x y, N.Joined x y)
    (T : N.Spanning r) (M : ℝ) : (N.combine (T.artificial M)).subdivide.Spherical := by
  have sphere : N.Spherical := ⟨conn,D,F,_,_,⟨R⟩⟩
  exact (L.augment T M).subdivide (sphere.augment T M).1

end Flow.Network.RotationMap.Tags

namespace Layout.Index.Ribbon
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

def tag : Half C → Arc C
  | (.fromV,c) | (.toV,c) => .inl c
  | (.along,c) | (.against,c) => .inr (.inr (.inl (I.next c)))
  | (.toF,c) | (.fromF,c) => .inr (.inr (.inr c))

private theorem tag_unique (x y : Half C) (h : tag I x = tag I y) :
    x = y ∨ across x = y := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  cases a <;> cases b <;> simp [tag,across] at h ⊢ <;> exact h

variable {I} [DecidableEq C] [Fintype V] [Fintype C] [Fintype F]

noncomputable def tags (rot : I.Ribbon)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    (rot.rotationMap euler).Tags where
  arc := tag I
  paired := by rintro ⟨t,c⟩; cases t <;> rfl
  distinct := tag_unique I
  ends := by
    rintro ⟨t,c⟩
    have ht : I.ty (I.next c) = I.ty c := congrArg I.kind (I.same_face c)
    cases t <;> cases h : I.ty c <;>
      simp [rotationMap,tag,tail,across,net,Network.combine,oriented,link,ht,h]

end Layout.Index.Ribbon

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E}

theorem subdivision_euler (part : G.Partitions)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    2 * Fintype.card G.subdivision.VertexIx + 2 * Fintype.card G.subdivision.FaceIx =
      Fintype.card G.subdivision.CornerIx + 4 := by
  have hc := corner_count part
  have hn : G.subdivision.vertices.length =
      G.vertices.length + G.subdivision.virtual.length := by simp [Layout.vertices,subdivision]
  have hf : G.subdivision.faces.length = G.inner.length + 1 := by simp [Layout.faces,subdivision]
  unfold Layout.corners at hc
  simp only [Layout.VertexIx, Layout.FaceIx, Layout.CornerIx, Fintype.card_fin]
  omega

theorem simple_spherical (I : G.subdivision.Indices) (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {r} (T : I.net.Spanning r) (M : ℝ) :
    (I.net.combine (T.artificial M)).subdivide.Simple ∧
    (I.net.combine (T.artificial M)).subdivide.Spherical := by
  have hi := part.incidences degree orient
  obtain ⟨R⟩ := subdivision_ribbon I hi part rot faces_ne
  have tags := R.tags (subdivision_euler part euler)
  have links := network_connected I hi part rot conn faces_ne
  exact ⟨augmented_simple I T M,tags.augmented_subdivide links T M⟩

end Plane
end ConvexOrthogonal
