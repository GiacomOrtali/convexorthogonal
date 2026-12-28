import ConvexOrthogonal.PlaneGraphs.IndexedSize

/-! §3.4. Undirected connectivity, and both artificial directions
along each existing adjacency. Parallel arcs are harmless. -/

namespace ConvexOrthogonal
open Flow

namespace Flow.Network
variable {V A : Type} (N : Network V A)

abbrev Joined (x y : V) :=
  Relation.EqvGen (fun u v => ∃ a, N.src a = u ∧ N.dst a = v) x y

def bidirect (M : ℝ) : Network V (A ⊕ A) :=
  ⟨Sum.elim N.src N.dst, Sum.elim N.dst N.src, fun _ => M⟩

theorem bidirect_connected (M : ℝ) (adj : ∀ x y, N.Joined x y) :
    (N.bidirect M).Connected := by
  let R := fun x y => ∃ a, (N.bidirect M).src a = x ∧ (N.bidirect M).dst a = y
  have both (x y) (h : N.Joined x y) :
      Relation.ReflTransGen R x y ∧ Relation.ReflTransGen R y x := by
    induction h with
    | rel x y h =>
      obtain ⟨a,rfl,rfl⟩ := h
      exact ⟨.single ⟨.inl a,rfl,rfl⟩,.single ⟨.inr a,rfl,rfl⟩⟩
    | refl => exact ⟨.refl,.refl⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ⟨ih.1.trans jk.1,jk.2.trans ih.2⟩
  exact fun x y => (both x y (adj x y)).1

end Flow.Network

namespace Layout.Index
variable {D : Type} {G : Layout D} (I : G.Indices)
abbrev Nodes (G : Layout D) := Node G.VertexIx G.CornerIx G.FaceIx

/-- Total extension is used solely to transport statements about dart
names. For names in the embedding, this is the corresponding corner. -/
noncomputable def node : D → Nodes G :=
  Function.extend I.name corner (fun _ => collector ⟨0, by simp [faces]⟩)

@[simp] theorem node_name (c) : I.node (I.name c) = corner c := by
  rw [node, I.unique.extend_apply]

theorem angular_adjacency (v) (d) (hd : d ∈ (I.corners v).map I.name) :
    I.net.Joined (vertex v) (I.node d) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  rw [node_name, ← (I.at_vertex c v).mp hc]
  exact .rel _ _ ⟨Sum.inl c, rfl, rfl⟩

theorem radial_adjacency (q) (d) (hd : d ∈ (I.boundary q).map I.name) :
    I.net.Joined (collector q) (I.node d) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  rw [node_name, ← (I.on_face c q).mp hc]
  let e : Arc G.CornerIx := .inr (.inr (.inr c))
  by_cases h : I.ty c = .I
  · apply Relation.EqvGen.symm
    refine .rel _ _ ⟨e,?_,?_⟩ <;> simp [e, net, Network.combine, oriented, link, h]
  · refine .rel _ _ ⟨e,?_,?_⟩ <;> simp [e, net, Network.combine, oriented, link, h]

theorem same_vertex {l} (hl : l ∈ G.vertices) {d e} (hd : d ∈ l) (he : e ∈ l) :
    I.net.Joined (I.node d) (I.node e) := by
  obtain ⟨v,rfl⟩ := (I.vertex_lists _).mp hl
  exact .trans _ _ _ (.symm _ _ (I.angular_adjacency v d hd)) (I.angular_adjacency v e he)

theorem same_boundary {q} (hq : q ∈ G.faces) {d e} (hd : d ∈ q.2) (he : e ∈ q.2) :
    I.net.Joined (I.node d) (I.node e) := by
  obtain ⟨j,rfl⟩ := (I.face_lists _).mp hq
  exact .trans _ _ _ (.symm _ _ (I.radial_adjacency j d hd)) (I.radial_adjacency j e he)

theorem to_corner (hv : ∀ l ∈ G.vertices, l ≠ []) (hf : ∀ q ∈ G.faces, q.2 ≠ [])
    (x : Nodes G) : ∃ q ∈ G.faces, ∃ d ∈ q.2, I.net.Joined x (I.node d) := by
  have face_of (c) (hx : I.net.Joined x (corner c)) :
      ∃ q ∈ G.faces, ∃ d ∈ q.2, I.net.Joined x (I.node d) := by
    exact ⟨_, (I.face_lists _).mpr ⟨I.face c,rfl⟩, I.name c,
      List.mem_map.mpr ⟨c,(I.on_face _ _).mpr rfl,rfl⟩, by rw [node_name]; exact hx⟩
  rcases x with v | c | q
  · have hne := hv _ ((I.vertex_lists _).mpr ⟨v,rfl⟩)
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    apply face_of c
    rw [← I.node_name]
    exact I.angular_adjacency v _ (List.mem_map.mpr ⟨_,hc,rfl⟩)
  · exact face_of c (.refl _)
  · have hq := (I.face_lists _).mpr ⟨q,rfl⟩
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (hf _ hq)
    exact ⟨_,hq,d,hd,I.radial_adjacency q d hd⟩

end Layout.Index
end ConvexOrthogonal
