import ConvexOrthogonal.PlaneGraphs.IncidenceConnectivity

/-!
# Connectivity of N(G) (§3.4)

The connectedness condition uses only the input graph: darts may move
at a vertex or along an edge. No flow-network property is a premise.
-/

namespace ConvexOrthogonal.Plane
open Flow
variable {E : Type} {G : Plane E}

def DartStep (G : Plane E) (x y : Dart E) : Prop :=
  (∃ l ∈ G.vertices, x ∈ l ∧ y ∈ l) ∨ (x.1 ∈ G.edges ∧ y = x.twin)

def DartConnected (G : Plane E) : Prop :=
  ∀ x ∈ darts G.edges, ∀ y ∈ darts G.edges, Relation.EqvGen G.DartStep x y

private theorem has_next {l : List (Dart E)} {x} (hx : x ∈ l) :
    ∃ y ∈ l, CyclicNext l x y := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have ne : b ++ a ++ [x] ≠ [] := by simp
  obtain ⟨y,ys,eq⟩ := List.exists_cons_of_ne_nil ne
  have hy : y ∈ b ++ a ++ [x] := by simp [eq]
  refine ⟨y,?_,a,b,rfl,by rw [eq]; rfl⟩
  simp at hy ⊢
  grind

private theorem mem_faces {l} (hl : l ∈ G.outer :: G.inner) :
    ∃ q ∈ G.faces, q.2 = l := by
  rcases List.mem_cons.mp hl with rfl | hi
  · exact ⟨(.O,_), by simp [faces], rfl⟩
  · exact ⟨(.I,l), by simp [faces, hi], rfl⟩

variable [DecidableEq E] (I : G.subdivision.Indices)

private theorem original_link {x y : Dart E} (h : G.DartStep x y)
    (part : G.Partitions) (rot : G.FollowsRotation) :
    I.net.Joined (I.node (.inl x)) (I.node (.inl y)) := by
  rcases h with ⟨v,hv,hx,hy⟩ | ⟨he,rfl⟩
  · exact I.same_vertex (G.mem_real hv) (List.mem_map.mpr ⟨_,hx,rfl⟩)
      (List.mem_map.mpr ⟨_,hy,rfl⟩)
  · obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp
      (part.walks.mem_iff.mpr ((mem_darts x _).mpr he))
    obtain ⟨z,hz,step⟩ := has_next hx
    obtain ⟨v,hv,next⟩ := rot l hl x z step
    obtain ⟨a,b,eq,hb⟩ := next
    have ht : x.twin ∈ v := by simp [eq]
    have hzv : z ∈ v := by
      have hm := List.mem_of_mem_head? (l := b ++ a ++ [x.twin]) hb
      rw [eq]
      simp at hm ⊢
      grind
    have radial : I.net.Joined (I.node (.inl x)) (I.node (.inl z)) := by
      obtain ⟨q,hq,hlq⟩ := mem_faces hl
      have sub : G.expandFace q ∈ G.subdivision.faces := by
        rw [subdivision_faces]
        exact List.mem_map.mpr ⟨_,hq,rfl⟩
      apply I.same_boundary sub
      · exact List.mem_flatMap.mpr ⟨x, hlq.symm ▸ hx, by simp [visit]⟩
      · exact List.mem_flatMap.mpr ⟨z, hlq.symm ▸ hz, by simp [visit]⟩
    exact .trans _ _ _ radial (I.same_vertex (G.mem_real hv)
      (List.mem_map.mpr ⟨_,hzv,rfl⟩) (List.mem_map.mpr ⟨_,ht,rfl⟩))

private theorem to_original (hi : G.Incidences) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (x : Layout.Index.Nodes G.subdivision) :
    ∃ d ∈ darts G.edges, I.net.Joined x (I.node (.inl d)) := by
  have hv : ∀ l ∈ G.subdivision.vertices, l ≠ [] := by
    intro l hl
    rcases List.mem_append.mp hl with r | v
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp r
      have := hi.degree k hk
      simp
      intro h
      rw [h] at this
      contradiction
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp v
      simp
  have hf : ∀ q ∈ G.subdivision.faces, q.2 ≠ [] := by
    intro q hq
    rw [subdivision_faces] at hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (faces_ne _ hr)
    have hm : Sum.inl d ∈ (G.expandFace r).2 :=
      List.mem_flatMap.mpr ⟨d,hd,by simp [visit]⟩
    exact List.ne_nil_of_mem hm
  obtain ⟨q,hq,c,hc,hx⟩ := I.to_corner hv hf x
  have hfq := hq
  rw [subdivision_faces] at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨d,hd,_⟩ := List.mem_flatMap.mp hc
  exact ⟨d, (mem_darts d _).mpr (hi.listed _ hr d hd),
    .trans _ _ _ hx (I.same_boundary hfq hc (List.mem_flatMap.mpr ⟨d,hd,by simp [visit]⟩))⟩

theorem network_connected (hi : G.Incidences) (part : G.Partitions)
    (rot : G.FollowsRotation) (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (x y : Layout.Index.Nodes G.subdivision) : I.net.Joined x y := by
  obtain ⟨d,hd,hx⟩ := to_original I hi faces_ne x
  obtain ⟨e,he,hy⟩ := to_original I hi faces_ne y
  have chain (d e : Dart E) (h : Relation.EqvGen G.DartStep d e) :
      I.net.Joined (I.node (.inl d)) (I.node (.inl e)) := by
    induction h with
    | rel _ _ step => exact original_link I step part rot
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  exact .trans _ _ _ hx (.trans _ _ _ (chain _ _ (conn d hd e he)) (.symm _ _ hy))

end ConvexOrthogonal.Plane
