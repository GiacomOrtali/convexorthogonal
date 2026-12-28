import ConvexOrthogonal.SeriesParallel.ParallelAcceptance

/-! §4.3, le:25 and le:boundary-faces. In two regular children the
inward sides form a simple boundary. The outward sides also form a
simple boundary. The proof uses disjointness of edge labels, the two
simple paths of each child and the absence of an extra pole visit. -/
namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {a : PortRecord ua} {b : PortRecord va} {tu tv : Join.Turn}

/-- A side lists the departing darts, so the endpoint is omitted.
The last two conditions rule out a visit to that endpoint on the way. -/
structure RegularSides (p : PartialShape G) (a : PortRecord ua) (b : PortRecord va) : Prop where
  inner : ∀ l ∈ G.inner, G.SimpleFace l
  left : G.SimpleFace p.left.darts
  right : G.SimpleFace p.right.darts
  left_end : ∀ i ∈ p.left.darts, i ∉ a.block
  right_end : ∀ i ∈ p.right.darts, i ∉ b.block

private def Once (block l : List (Dart E)) : Prop :=
  ∀ i ∈ block, ∀ k ∈ block, i ∈ l → k ∈ l → i = k

private def From (G : Plane E) (l : List (Dart E)) : Prop := ∀ i ∈ l, i.1 ∈ G.edges

private theorem from_walk (pg : G.Partitions) {l} (hl : l ∈ G.outer :: G.inner) : From G l :=
  fun _ hi => (Plane.mem_darts _ _).mp
    (pg.walks.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hi⟩))

private theorem from_sides (p : PartialShape G) : From G p.right.darts ∧ From G p.left.darts := by
  have h := from_walk p.partition List.mem_cons_self
  rw [p.cut] at h
  exact ⟨fun _ hi => h _ (List.mem_append_left _ hi),fun _ hi => h _ (List.mem_append_right _ hi)⟩

private theorem block_once {d} (h : p.MatchesAt d a) {l} (hl : G.SimpleFace l) :
    Once a.block l := by
  obtain ⟨_,i,k,hv,e⟩ := h.spec.1
  rw [← e]
  exact fun _ hi _ hk => hl _ hv _ (List.perm_append_comm.mem_iff.mp hi)
    _ (List.perm_append_comm.mem_iff.mp hk)

private theorem from_pole {d} (h : p.MatchesAt d a) : From G a.block := by
  obtain ⟨_,i,k,hv,e⟩ := h.spec.1
  rw [← e]
  exact fun t ht => (Plane.mem_darts _ _).mp (p.partition.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,hv,List.perm_append_comm.mem_iff.mp ht⟩))

private theorem merge_once {α β l m : List (Dart E)}
    (edges : (G.edges ++ H.edges).Nodup)
    (fa : From G α) (fb : From H β) (fl : From G l) (fm : From H m)
    (ha : Once α l) (hb : Once β m) (single : (∀ i ∈ l, i ∉ α) ∨ (∀ i ∈ m, i ∉ β)) :
    Once (α ++ β) (l ++ m) := by
  have origin (i) (hi : i ∈ α ++ β) (hl : i ∈ l ++ m) :
      (i ∈ α ∧ i ∈ l) ∨ (i ∈ β ∧ i ∈ m) := by
    have nd := (List.nodup_append.mp edges).2.2
    rcases List.mem_append.mp hi with a | b <;> rcases List.mem_append.mp hl with c | d
    · exact .inl ⟨a,c⟩
    · exact False.elim (nd _ (fa _ a) _ (fm _ d) rfl)
    · exact False.elim (nd _ (fl _ c) _ (fb _ b) rfl)
    · exact .inr ⟨b,d⟩
  intro i hi k hk hl hm
  rcases origin i hi hl with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases origin k hk hm with ⟨c,d⟩ | ⟨c,d⟩
  · exact ha i a k c b d
  · exact False.elim (single.elim (fun h => h i b a) (fun h => h k d c))
  · exact False.elim (single.elim (fun h => h k d c) (fun h => h i b a))
  · exact hb i a k c b d

private theorem empty_from (G : Plane E) : From G [] := fun _ h => False.elim (by contradiction)
private theorem empty_once (l : List (Dart E)) : Once [] l := fun _ h => False.elim (by contradiction)
private theorem empty_simple (G : Plane E) : G.SimpleFace [] :=
  fun _ _ _ _ _ _ h => False.elim (by contradiction)

namespace Gluing
variable (j : Gluing p q x y s tu tv)

private theorem simple {l m} (fl : From G l) (fm : From H m) (hl : G.SimpleFace l) (hm : H.SimpleFace m)
    (hu : (∀ i ∈ l, i ∉ x.portU.block) ∨ (∀ i ∈ m, i ∉ y.portU.block))
    (hv : (∀ i ∈ l, i ∉ x.portV.block) ∨ (∀ i ∈ m, i ∉ y.portV.block)) :
    j.graph.SimpleFace (l ++ m) := by
  intro w hw
  change Once w _
  rcases List.mem_cons.mp hw with rfl | hw
  · rw [j.atU.blocks]
    have h := merge_once j.disjoint (from_pole j.A.U.matchesAt) (from_pole j.B.U.matchesAt) fl fm
      (block_once j.A.U.matchesAt hl) (block_once j.B.U.matchesAt hm) hu
    exact fun _ hi _ hk => h _ (List.perm_append_comm.mem_iff.mp hi)
      _ (List.perm_append_comm.mem_iff.mp hk)
  rcases List.mem_cons.mp hw with rfl | hw
  · rw [j.atV.blocks]
    exact merge_once j.disjoint (from_pole j.A.V.matchesAt) (from_pole j.B.V.matchesAt) fl fm
      (block_once j.A.V.matchesAt hl) (block_once j.B.V.matchesAt hm) hv
  rcases List.mem_append.mp hw with ha | hb
  · have fromA : From G w := fun _ h => (j.A.other ha h).1
    have orig := j.A.U.split.mem_iff.mpr
      (List.mem_cons_of_mem _ (j.A.split.mem_iff.mpr (List.mem_cons_of_mem _ ha)))
    simpa only [List.append_nil] using merge_once j.disjoint fromA (empty_from H) fl fm
      (hl _ orig) (empty_once m) (.inr (by simp))
  · have fromB : From H w := fun _ h => (j.B.other hb h).1
    have orig := j.B.U.split.mem_iff.mpr
      (List.mem_cons_of_mem _ (j.B.split.mem_iff.mpr (List.mem_cons_of_mem _ hb)))
    exact merge_once j.disjoint (empty_from G) fromB fl fm
      (empty_once l) (hm _ orig) (.inl (by simp))

/-- The embedding property used by the convexity characterization,
including simplicity of the newly enclosed face. -/
theorem simple_faces (ga : RegularSides p x.portU x.portV) (gb : RegularSides q y.portU y.portV) :
    ∀ l ∈ j.graph.outer :: j.graph.inner, j.graph.SimpleFace l := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | h
  · have hh := j.simple (from_sides p).2 (from_sides q).1 ga.left gb.right
      (.inl ga.left_end) (.inr gb.right_end)
    exact fun _ hw _ hi _ hk h₁ h₂ =>
      hh _ hw _ hi _ hk (List.perm_append_comm.mem_iff.mp h₁) (List.perm_append_comm.mem_iff.mp h₂)
  rcases List.mem_cons.mp h with rfl | h
  · exact j.simple (from_sides p).1 (from_sides q).2 ga.right gb.left
      (.inr gb.left_end) (.inl ga.right_end)
  rcases List.mem_append.mp h with ha | hb
  · simpa only [List.append_nil] using
      j.simple (from_walk p.partition (List.mem_cons_of_mem _ ha)) (empty_from H)
        (ga.inner l ha) (empty_simple H) (.inr (by simp)) (.inr (by simp))
  · exact j.simple (empty_from G) (from_walk q.partition (List.mem_cons_of_mem _ hb))
      (empty_simple G) (gb.inner l hb) (.inl (by simp)) (.inl (by simp))

/-- The two exposed paths also satisfy the endpoint condition, so the
same lemma can be applied again in a P3 composition. -/
theorem regular (ga : RegularSides p x.portU x.portV) (gb : RegularSides q y.portU y.portV)
    {z : PartialShape j.graph} (hl : z.left = p.left) (hr : z.right = q.right) :
    RegularSides z s.portU s.portV := by
  have ho := j.simple_faces ga gb j.graph.outer List.mem_cons_self
  have nd := (List.nodup_append.mp j.disjoint).2.2
  refine ⟨fun l h => j.simple_faces ga gb l (List.mem_cons_of_mem _ h),?_,?_,?_,?_⟩
  · rw [hl]
    exact fun _ hw _ hi _ hk h₁ h₂ =>
      ho _ hw _ hi _ hk (List.mem_append_right _ h₁) (List.mem_append_right _ h₂)
  · rw [hr]
    exact fun _ hw _ hi _ hk h₁ h₂ =>
      ho _ hw _ hi _ hk (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)
  · rw [hl,j.atU.blocks]
    intro i hi hm
    rcases List.mem_append.mp hm with hb | ha
    · exact nd _ ((from_sides p).2 _ hi) _ (from_pole j.B.U.matchesAt _ hb) rfl
    · exact ga.left_end _ hi ha
  · rw [hr,j.atV.blocks]
    intro i hi hm
    rcases List.mem_append.mp hm with ha | hb
    · exact nd _ (from_pole j.A.V.matchesAt _ ha) _ ((from_sides q).1 _ hi) rfl
    · exact gb.right_end _ hi hb

end Gluing
end ConvexOrthogonal.Parallel
