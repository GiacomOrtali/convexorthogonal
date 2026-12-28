import ConvexOrthogonal.SeriesParallel.TripleCut
import ConvexOrthogonal.SeriesParallel.SeriesEquivalence
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-! §§4.2–4.3, le:24–26. Connectivity is needed in addition to the Euler
identity and local rotation rule. For all three types of join, a path
in a child is also a path in the parent and the two children meet in
at least one merged vertex. The proof uses no angles or states. -/
namespace ConvexOrthogonal
variable {E : Type} {G H K I : Plane E}

private def retains (G K : Plane E) : Prop :=
  ∀ l ∈ G.vertices, ∃ t ∈ K.vertices, l ⊆ t

private theorem lift_path (h : retains G K) (sub : G.edges ⊆ K.edges)
    {i j} (path : Relation.EqvGen G.DartStep i j) : Relation.EqvGen K.DartStep i j := by
  induction path with
  | rel i j step =>
    apply Relation.EqvGen.rel
    rcases step with ⟨l,hl,hi,hj⟩ | ⟨he,hj⟩
    · obtain ⟨t,ht,le⟩ := h l hl
      exact .inl ⟨t,ht,le hi,le hj⟩
    · exact .inr ⟨sub he,hj⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hk => exact .trans _ _ _ ih hk

private theorem union_connected (hg : G.DartConnected) (hh : H.DartConnected)
    (edges : K.edges = G.edges ++ H.edges) (a : retains G K) (b : retains H K)
    {d e} (hd : d ∈ Plane.darts G.edges) (he : e ∈ Plane.darts H.edges)
    (link : K.DartStep e d) : K.DartConnected := by
  have reach (x) (hx : x ∈ Plane.darts K.edges) : Relation.EqvGen K.DartStep x d := by
    rw [edges,Plane.mem_darts] at hx
    rcases List.mem_append.mp hx with ha | hb
    · exact lift_path a (by rw [edges]; exact List.subset_append_left _ _)
        (hg x ((Plane.mem_darts _ _).mpr ha) d hd)
    · exact .trans _ _ _ (lift_path b (by rw [edges]; exact List.subset_append_right _ _)
        (hh x ((Plane.mem_darts _ _).mpr hb) e he)) (.rel _ _ link)
  exact fun x hx y hy => .trans _ _ _ (reach _ hx) (.symm _ _ (reach _ hy))

private theorem first_dart (A : Series.Branch G) : A.d ∈ Plane.darts G.edges :=
  A.vertices.mem_iff.mp (List.mem_append_left _ List.mem_cons_self)

private theorem series_retains (A : Series.Branch G)
    (others : A.others ⊆ K.vertices) {v} (hv : v ∈ K.vertices) (ha : A.darts ⊆ v) :
    retains G K := by
  intro l hl
  rcases List.mem_cons.mp (A.split.mem_iff.mp hl) with rfl | h
  · rw [Series.Branch.darts,← A.block] at ha
    exact ⟨v,hv,fun _ hx => ha (List.perm_append_comm.mem_iff.mp hx)⟩
  · exact ⟨l,others h,fun _ hx => hx⟩

theorem Series.Cut.connected (c : Series.Cut G H) (hg : G.DartConnected)
    (hh : H.DartConnected) : c.graph.DartConnected := by
  have hw : c.A.darts ++ c.B.darts ∈ c.graph.vertices := List.mem_cons_self
  refine union_connected hg hh rfl ?_ ?_ (first_dart c.A) (first_dart c.B) ?_
  · exact series_retains c.A (fun _ hx => by simp [Series.Cut.graph,hx]) hw
      (List.subset_append_left _ _)
  · exact series_retains c.B (fun _ hx => by simp [Series.Cut.graph,hx]) hw
      (List.subset_append_right _ _)
  · exact .inl ⟨_,hw,List.mem_append_right _ List.mem_cons_self,
      List.mem_append_left _ List.mem_cons_self⟩

theorem Series.Gluing.connected {p : PartialShape G} {q : PartialShape H}
    {w w' : PoleSpec (Dart E)} {a : PortRecord w} {b : PortRecord w'} {l r : Join.Turn}
    (j : Series.Gluing p q a b l r) (du : p.right.start ∉ a.block) (dv : q.left.start ∉ b.block)
    (hg : G.DartConnected) (hh : H.DartConnected) : j.graph.DartConnected := by
  rw [← j.graph_eq du dv]
  exact (j.toCut du dv).connected hg hh

private theorem parallel_retains (A : Parallel.Branch G)
    (others : A.others ⊆ K.vertices) {u v} (hu : u ∈ K.vertices) (hv : v ∈ K.vertices)
    (hau : A.U.darts ⊆ u) (hav : A.V.darts ⊆ v) : retains G K := by
  intro l hl
  rcases List.mem_cons.mp (A.U.split.mem_iff.mp hl) with rfl | h
  · rw [Series.Branch.darts,← A.U.block] at hau
    exact ⟨u,hu,fun _ hx => hau (List.perm_append_comm.mem_iff.mp hx)⟩
  rcases List.mem_cons.mp (A.split.mem_iff.mp h) with rfl | h
  · rw [Series.Branch.darts,← A.V.block] at hav
    exact ⟨v,hv,fun _ hx => hav (List.perm_append_comm.mem_iff.mp hx)⟩
  · exact ⟨l,others h,fun _ hx => hx⟩

theorem Parallel.Cut.connected (c : Parallel.Cut G H) (hg : G.DartConnected)
    (hh : H.DartConnected) : c.graph.DartConnected := by
  have hu : c.B.U.darts ++ c.A.U.darts ∈ c.graph.vertices := List.mem_cons_self
  have hv : c.A.V.darts ++ c.B.V.darts ∈ c.graph.vertices := List.mem_cons_of_mem _ List.mem_cons_self
  refine union_connected hg hh rfl ?_ ?_ (first_dart c.A.U) (first_dart c.B.U) ?_
  · exact parallel_retains c.A (fun _ hx => by simp [Parallel.Cut.graph,hx]) hu hv
      (List.subset_append_right _ _) (List.subset_append_left _ _)
  · exact parallel_retains c.B (fun _ hx => by simp [Parallel.Cut.graph,hx]) hu hv
      (List.subset_append_left _ _) (List.subset_append_right _ _)
  · exact .inl ⟨_,hu,List.mem_append_left _ List.mem_cons_self,
      List.mem_append_right _ List.mem_cons_self⟩

theorem Triple.Cut.connected (c : Triple.Cut G H I) (hg : G.DartConnected)
    (hh : H.DartConnected) (hi : I.DartConnected) : c.graph.DartConnected :=
  c.second.connected (c.first.connected hg hh) hi

end ConvexOrthogonal

