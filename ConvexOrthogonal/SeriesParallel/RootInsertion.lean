import ConvexOrthogonal.SeriesParallel.RootRestriction

/-! §4.4 `le:27`. Assign the bend word of the new edge and the four
sector entries independent of the shape on its complement. At the two
old poles the corrected outer angles are split by the new darts. These
are assignments. Their admissibility is a separate closure test. -/
namespace ConvexOrthogonal.Plane.Removal
variable {E : Type} {G : Plane E} {d : Dart E} (r : Removal G d)

theorem edge_ne (h : G.Partitions) {e : E} (he : e ∈ r.edges) : e ≠ d.1 :=
  fun eq => (List.nodup_cons.mp (r.es.nodup h.unique)).1 (eq ▸ he)

theorem face_dart_ne (h : G.Partitions) {x : Dart E}
    (hx : x ∈ (r.graph.outer :: r.inner).flatten) : x.1 ≠ d.1 :=
  r.edge_ne h ((mem_darts _ _).mp ((r.partitions h).walks.mem_iff.mp hx))

theorem vertex_dart_ne (h : G.Partitions) {x : Dart E}
    (hx : x ∈ r.graph.vertices.flatten) : x.1 ≠ d.1 :=
  r.edge_ne h ((mem_darts _ _).mp ((r.partitions h).vertices.mem_iff.mp hx))

private theorem other {x y : Dart E} (h : x.1 ≠ y.1) : x ≠ y ∧ x ≠ y.twin :=
  ⟨fun he => h (congrArg Prod.fst he), fun he => by subst x; exact h rfl⟩

variable [DecidableEq E] (z : Shape E) (w : Word) (ui vi uo vo : Option Letter)

/-- The input word is in the storage orientation (the false dart).
The four sectors are in the order used by Join.closure. -/
def extend : Shape E where
  sector x :=
    if x = d.twin then ui
    else if x = d then vo
    else if x = r.L.start then vi
    else if x = r.R.start then uo
    else z.sector x
  bends e := if e = d.1 then w else z.bends e

@[simp] theorem extend_ui : (r.extend z w ui vi uo vo).sector d.twin = ui := by simp [extend]

@[simp] theorem extend_vo : (r.extend z w ui vi uo vo).sector d = vo := by
  have he : d ≠ d.twin := by obtain ⟨e,b⟩ := d; cases b <;> simp [Dart.twin]
  simp [extend,he]

theorem extend_vi (h : G.Partitions) :
    (r.extend z w ui vi uo vo).sector r.L.start = vi := by
  have hne := other (r.face_dart_ne h (x := r.L.start) (by simp [graph,Side.darts]))
  simp [extend,hne.1,hne.2]

theorem extend_uo (h : G.Partitions) :
    (r.extend z w ui vi uo vo).sector r.R.start = uo := by
  have hne := other (r.face_dart_ne h (x := r.R.start) (by simp [graph,Side.darts]))
  simp [extend,hne.1,hne.2,(r.walk_distinct h).1]

@[simp] theorem extend_bends : (r.extend z w ui vi uo vo).bends d.1 = w := by simp [extend]

theorem extend_bends_other (e : E) (he : e ≠ d.1) :
    (r.extend z w ui vi uo vo).bends e = z.bends e := by simp [extend,he]

theorem extend_turns {x : Dart E} (hx : x.1 ≠ d.1) :
    (r.extend z w ui vi uo vo).turns x = z.turns x := by simp [Shape.turns,extend,hx]

theorem extend_agrees {x : Dart E} (hd : x ≠ d) (ht : x ≠ d.twin)
    (hl : x ≠ r.L.start) (hr : x ≠ r.R.start) :
    (r.extend z w ui vi uo vo).sector x = z.sector x := by simp [extend,hd,ht,hl,hr]

theorem extend_vertex (h : G.Partitions) {x : Dart E}
    (hx : x ∈ r.ur ++ r.vr ++ r.vertices.flatten) :
    (r.extend z w ui vi uo vo).sector x = z.sector x := by
  have hv := (r.vertex_distinct h).2 x hx
  have he := other (r.vertex_dart_ne h (x := x) (by
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx <;> simp [graph,hx]))
  exact r.extend_agrees z w ui vi uo vo he.1 he.2 hv.2 hv.1

theorem extend_walk (h : G.Partitions) {x : Dart E}
    (hx : x ∈ r.R.rest ++ r.L.rest ++ r.inner.flatten) :
    (r.extend z w ui vi uo vo).sector x = z.sector x := by
  have hv := (r.walk_distinct h).2 x hx
  have he := other (r.face_dart_ne h (x := x) (by
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx <;> simp [graph,Side.darts,hx]))
  exact r.extend_agrees z w ui vi uo vo he.1 he.2 hv.2 hv.1

theorem extend_inherited (h : G.Partitions) {p : Side E} (hp : p = r.L ∨ p = r.R) :
    p.Inherited (r.extend z w ui vi uo vo) z := by
  constructor
  · intro x hx
    apply r.extend_turns
    apply r.face_dart_ne h
    rcases hp with rfl | rfl <;> simp [graph,hx]
  · intro x hx
    apply r.extend_walk _ _ _ _ _ _ h
    rcases hp with rfl | rfl <;> simp [hx]

theorem extend_otherSides (h : G.Partitions) :
    r.otherSides (r.extend z w ui vi uo vo) = r.otherSides z := by
  have hl := r.extend_inherited z w ui vi uo vo h (p := r.L) (.inl rfl)
  have hr := r.extend_inherited z w ui vi uo vo h (p := r.R) (.inr rfl)
  rw [otherSides,otherSides,hl.word_eq,hr.word_eq]

theorem extend_inner (h : G.Partitions) {l : List (Dart E)} (hl : l ∈ r.inner) :
    (r.extend z w ui vi uo vo).boundary l = z.boundary l := by
  unfold Shape.boundary
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  have hm := List.mem_flatten.mpr (show ∃ a ∈ r.inner, x ∈ a from ⟨l,hl,hx⟩)
  have hs := r.extend_walk z w ui vi uo vo h (List.mem_append.mpr (.inr hm))
  have he := r.face_dart_ne h (x := x) (by simp [hm])
  rw [Shape.chunk, Shape.chunk, hs, r.extend_turns z w ui vi uo vo he]

theorem extend_complement_cost (h : G.Partitions) :
    r.graph.cost (r.extend z w ui vi uo vo) = r.graph.cost z := by
  unfold Plane.cost
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [r.extend_bends_other z w ui vi uo vo x (r.edge_ne h hx)]

theorem extend_cost (h : G.Partitions) :
    G.cost (r.extend z w ui vi uo vo) = w.length + r.graph.cost z := by
  rw [r.cost, r.extend_bends, r.extend_complement_cost z w ui vi uo vo h]

end ConvexOrthogonal.Plane.Removal

