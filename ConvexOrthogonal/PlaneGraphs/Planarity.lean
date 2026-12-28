import ConvexOrthogonal.PlaneGraphs.VisitTwin
import ConvexOrthogonal.PlaneGraphs.RibbonFaces
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-!
# Planarity of N(G) and its tree augmentation (§3.4, `th:1`)

All hypotheses refer to the unexpanded plane input. The constructions
use the given face order on the sphere, including the outer face.
-/
namespace ConvexOrthogonal.Plane
open Flow
variable {E : Type} {G : Plane E}

private def direction : SubDart E → Bool
  | .inl d => d.2
  | .inr (_,_,b) => b

variable [DecidableEq E] (I : G.subdivision.Indices)

private theorem direction_visit {x : SubDart E} {d} (h : x ∈ G.visit d) :
    direction x = d.2 := by
  rcases List.mem_cons.mp h with rfl | hm
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    rfl

private theorem face_of_index (q : G.subdivision.FaceIx) :
    ∃ r ∈ G.faces, (I.boundary q).map I.name = r.2.flatMap G.visit := by
  have h := (I.face_lists _).mpr ⟨q,rfl⟩
  rw [subdivision_faces] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,hr,congrArg Prod.snd he.symm⟩

private theorem index_visit (hi : G.Incidences) (c : G.subdivision.CornerIx) :
    ∃ d : Dart E, d.1 ∈ G.edges ∧ I.name c ∈ G.visit d := by
  obtain ⟨r,hr,he⟩ := face_of_index I (I.face c)
  have hm := List.mem_map_of_mem (f := I.name) ((I.on_face c _).mpr rfl)
  rw [he] at hm
  obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp hm
  exact ⟨d,hi.listed _ hr _ hd,hc⟩

private theorem all_vertices (hi : G.Incidences) : Function.Surjective I.owner := by
  intro v
  have hm := (I.vertex_lists _).mpr ⟨v,rfl⟩
  have ne : (I.corners v).map I.name ≠ [] := by
    rcases List.mem_append.mp hm with hr | ht
    · have h := subdivision_degree hi _ hr
      intro e
      rw [e] at h
      contradiction
    · obtain ⟨p,_,e⟩ := List.mem_map.mp ht
      simp [← e]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨c,hc,_⟩ := List.mem_map.mp hx
  exact ⟨c,(I.at_vertex c _).mp hc⟩

private theorem all_faces (hne : ∀ q ∈ G.faces, q.2 ≠ []) : Function.Surjective I.face := by
  intro q
  obtain ⟨r,hr,he⟩ := face_of_index I q
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (hne _ hr)
  have hm : Sum.inl d ∈ (I.boundary q).map I.name := by
    rw [he]
    exact List.mem_flatMap.mpr ⟨d,hd,by simp [visit]⟩
  obtain ⟨c,hc,_⟩ := List.mem_map.mp hm
  exact ⟨c,(I.on_face c _).mp hc⟩

theorem subdivision_ribbon (hi : G.Incidences) (part : G.Partitions) (hf : G.FollowsRotation)
    (hne : ∀ q ∈ G.faces, q.2 ≠ []) : Nonempty I.Ribbon := by
  obtain ⟨σ,orbits,hv⟩ := I.at_vertices
  let μ := I.move σ.symm ∘ I.move I.next
  have vt (d : Dart E) (hd : d.1 ∈ G.edges) :
      (G.visit d).map μ = (G.visit d.twin).reverse := visit_twin I part hf hv d hd
  have twice (d : Dart E) (hd : d.1 ∈ G.edges) :
      (G.visit d).map (μ ∘ μ) = (G.visit d).map id := by
    have inv : d.twin.twin = d := by simp [Dart.twin]
    rw [← List.map_map, vt d hd, List.map_reverse, vt d.twin hd, inv,
      List.reverse_reverse,List.map_id]
  refine ⟨⟨σ,direction ∘ I.name,all_vertices I hi,all_faces I hne,orbits,I.face_orbit,?_,?_⟩⟩
  · intro c
    obtain ⟨d,hd,hc⟩ := index_visit I hi c
    have h := List.map_inj_left.mp (twice d hd) (I.name c) hc
    apply I.unique
    simpa [μ] using h
  · intro c
    obtain ⟨d,hd,hc⟩ := index_visit I hi c
    have hm := List.mem_map_of_mem (f := μ) hc
    rw [vt d hd, List.mem_reverse] at hm
    have h : direction (μ (I.name c)) = !(direction (I.name c)) := by
      rw [direction_visit hm,direction_visit hc]
      rfl
    simpa [μ] using h

theorem network_spherical (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    I.net.Spherical := by
  have hi := part.incidences degree orient
  obtain ⟨R⟩ := subdivision_ribbon I hi part rot faces_ne
  apply R.spherical (network_connected I hi part rot conn faces_ne)
  have hc := corner_count part
  have hn : G.subdivision.vertices.length =
      G.vertices.length + G.subdivision.virtual.length := by simp [Layout.vertices,subdivision]
  have hf : G.subdivision.faces.length = G.inner.length + 1 := by simp [Layout.faces,subdivision]
  unfold Layout.corners at hc
  simp only [Layout.VertexIx, Layout.FaceIx, Layout.CornerIx, Fintype.card_fin]
  omega

theorem augmented_spherical (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {r} (T : I.net.Spanning r) (M : ℝ) :
    (I.net.combine (T.artificial M)).Spherical :=
  (network_spherical I part rot conn faces_ne degree orient euler).augment T M

end ConvexOrthogonal.Plane
