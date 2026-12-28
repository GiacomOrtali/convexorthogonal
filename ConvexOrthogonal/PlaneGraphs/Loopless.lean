import ConvexOrthogonal.PlaneGraphs.Simple

/-!
# No loops before the optional subdivision (§3.4)

Each old dart accounts for at least two corners on its face. Hence a
memory arc never returns immediately to its own node. Other original
arcs join different kinds of nodes, and tree arcs cannot be loops.
-/
namespace ConvexOrthogonal
open Flow

namespace Flow.Network
variable {V A : Type} {N : Network V A} {r : V}

theorem Loopless.augment (h : N.Loopless) (T : N.Spanning r) (M : ℝ) :
    (N.combine (T.artificial M)).Loopless := by
  have ne (x) : T.parent x ≠ x.val :=
    fun eq => (ne_of_lt (T.decreases x)) (congrArg _ eq)
  rintro (a | x | x)
  · exact h a
  · exact (ne x).symm
  · exact ne x

end Flow.Network

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

private theorem memory_ne (c : G.subdivision.CornerIx) : I.next c ≠ c := by
  intro eq
  have all (x) (hx : x ∈ (I.boundary (I.face c)).map I.name) : x = I.name c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := (I.face_orbit i c).mp ((I.on_face _ _).mp hi)
    have he := h.invariant (fun j => j = c) (by
      intro j
      exact propext ⟨fun h => I.next.injective (h.trans eq.symm),fun h => h.symm ▸ eq⟩)
    exact congrArg I.name (he.mpr rfl)
  have hm := (I.face_lists _).mpr ⟨I.face c,rfl⟩
  rw [subdivision_faces] at hm
  obtain ⟨q,_,he⟩ := List.mem_map.mp hm
  have row : (I.boundary (I.face c)).map I.name = q.2.flatMap G.visit := congrArg Prod.snd he.symm
  have hc := List.mem_map_of_mem (f := I.name) ((I.on_face c _).mpr rfl)
  rw [row] at hc all
  obtain ⟨d,hd,_⟩ := List.mem_flatMap.mp hc
  have ha := all (.inl d) (List.mem_flatMap.mpr ⟨d,hd,by simp [visit]⟩)
  have pos : 0 ∈ G.positions d.1 := by
    simp only [positions,List.mem_range,slots]
    split <;> decide
  have hb := all (.inr (d.1,0,d.2)) (List.mem_flatMap.mpr ⟨d,hd,by
    simp only [visit,List.mem_cons]
    right
    exact List.mem_map.mpr ⟨0,by split <;> simp [pos],rfl⟩⟩)
  exact Sum.inl_ne_inr (ha.trans hb.symm)

open Layout.Index in
theorem network_loopless : I.net.Loopless := by
    rintro (c | c | c | c)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · have h : I.next.symm c ≠ c := by
        intro he
        exact memory_ne I c ((congrArg I.next he).symm.trans (Equiv.apply_symm_apply _ _))
      by_cases k : I.ty c = .I <;>
        simp [net,Network.combine,oriented,link,k,corner,h,Ne.symm h]
    · by_cases k : I.ty c = .I <;>
        simp [net,Network.combine,oriented,link,k,corner,collector]

theorem augmented_simple {r} (T : I.net.Spanning r) (M : ℝ) :
    (I.net.combine (T.artificial M)).subdivide.Simple :=
  ((network_loopless I).augment T M).simple

theorem simple_size (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    let n := G.vertices.length
    let A := G.ArcIx ⊕ G.TreeIx
    Fintype.card (Layout.Index.Nodes G.subdivision ⊕ A) ≤ 207*n + 4 ∧
      Fintype.card (A ⊕ A) ≤ 340*n + 4 := by
  have he := part.max_edges deg
  have hc := corner_count part
  have hv := G.virtual_count
  have hn := (network_size part deg euler).1
  dsimp only
  have sz := Network.subdivide_size (V := Layout.Index.Nodes G.subdivision)
    (A := G.ArcIx ⊕ G.TreeIx)
  rw [sz.1,sz.2,node_count,Fintype.card_sum,G.arc_numbers.1,tree_count]
  omega

end Plane
end ConvexOrthogonal
