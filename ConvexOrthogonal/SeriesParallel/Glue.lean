import ConvexOrthogonal.SeriesParallel.RootRestriction

/-! §4.5 le:27. Converse direction for a given rotation system and
its deletion. There are just two new cyclic tests. At the poles
the two incident angles add up to the old angle, which may be four. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} {G : Plane E} {d : Dart E} {s : Shape E}

theorem After.recover {l : List (Dart E)} {p : Side E} {t : PathType}
    (h : After l d p.darts)
    (hw : Join.Closed t (Join.face (s.turns d) (s.sector p.start) (p.word s) (s.sector d))) :
    Join.Closed t (s.boundary l) := by
  obtain ⟨a,b,rfl,he⟩ := h
  have hp : (s.sector p.start).toList ++ p.word s = s.boundary b ++ s.boundary a := by
    rw [← Shape.boundary_append, ← he]
    simp [Side.word, Side.darts, Shape.boundary, Shape.chunk]
  unfold Join.face Join.path at hw
  rw [List.append_assoc (s.turns d),hp] at hw
  have ha : Join.Closed t ((s.turns d ++ s.boundary b) ++
      (s.boundary a ++ (s.sector d).toList)) := by
    simpa only [List.append_assoc] using hw
  simpa [Shape.boundary, Shape.chunk, List.append_assoc] using ha.rotate

namespace Removal
variable (r : Removal G d)

theorem restore_faces (inside : ∀ l ∈ r.inner, Join.Closed .I (s.boundary l))
    (ok : Join.closure (edgeSides s d) (r.otherSides s) (s.sector d.twin)
      (s.sector r.L.start) (s.sector r.R.start) (s.sector d)) :
    ∀ q ∈ G.faces, q.1.faceWord (s.boundary q.2) true := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · have ho : Join.Closed .O (Join.face (r.R.word s) (s.sector d) (s.turns d)
        (s.sector r.R.start)) := ok.2
    apply r.outerCut.recover
    unfold Join.face Join.path at ho ⊢
    rw [List.append_assoc (s.turns d ++ _)]
    rw [List.append_assoc (r.R.word s ++ _)] at ho
    exact ho.rotate
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp (r.fs.mem_iff.mp hl) with rfl | hm
    · exact r.innerCut.recover ok.1
    · exact inside l hm

private theorem eq_sum {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h g => exact h.trans g

variable [DecidableEq E]

theorem restore_sectors (h : G.Partitions)
    (sec : ∀ l ∈ r.graph.vertices, (l.map (r.angle s)).sum = 4) :
    ∀ l ∈ G.vertices, SectorSum l s.sector := by
  have agree (l) (hl : l ⊆ r.ur ++ r.vr ++ r.vertices.flatten) :
      l.map (r.angle s) = l.map (sectorSize ∘ s.sector) :=
    List.map_congr_left fun x hx => r.unchanged s ((r.vertex_distinct h).2 x (hl hx))
  intro l hl
  unfold SectorSum
  rcases List.mem_cons.mp (r.vs.mem_iff.mp hl) with rfl | ht
  · have hu := sec (r.R.start :: r.ur) (by simp [graph])
    rw [List.map_cons, List.sum_cons,r.angle_u,
      agree r.ur (by intro x hx; simp [hx])] at hu
    rw [eq_sum (r.atU.perm.map _)]
    simp only [List.map_cons, Function.comp_apply,List.sum_cons]
    omega
  rcases List.mem_cons.mp ht with rfl | hm
  · have hv := sec (r.L.start :: r.vr) (by simp [graph])
    rw [List.map_cons, List.sum_cons,r.angle_v s h,
      agree r.vr (by intro x hx; simp [hx])] at hv
    rw [eq_sum (r.atV.perm.map _)]
    simp only [List.map_cons, Function.comp_apply,List.sum_cons]
    omega
  · rw [← agree l (by
      intro x hx
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨l,hm,hx⟩))]
    exact sec l (by simp [graph,hm])

/-- No assumption on either of the two faces to be formed. The sector
condition is checked on the remaining vertex blocks after merging. -/
theorem glue (h : G.Partitions)
    (sec : ∀ l ∈ r.graph.vertices, (l.map (r.angle s)).sum = 4)
    (inside : ∀ l ∈ r.inner, Join.Closed .I (s.boundary l))
    (ok : Join.closure (edgeSides s d) (r.otherSides s) (s.sector d.twin)
      (s.sector r.L.start) (s.sector r.R.start) (s.sector d)) :
    G.Convex s ∧ G.cost s = (s.bends d.1).length + r.graph.cost s :=
  ⟨⟨r.restore_sectors h sec,r.restore_faces inside ok⟩,r.cost s⟩

theorem closure_iff (h : G.Partitions)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    G.Convex s ↔
      (∃ p : PartialShape r.graph, p.shape = s ∧ p.angle = r.angle s ∧
        p.left = r.L ∧ p.right = r.R ∧ p.kind = .IO) ∧
      Join.closure (edgeSides s d) (r.otherSides s) (s.sector d.twin)
        (s.sector r.L.start) (s.sector r.R.start) (s.sector d) := by
  constructor
  · intro hc
    exact ⟨⟨r.restrict h hc euler,rfl,rfl,rfl,rfl,rfl⟩,r.closure hc⟩
  · rintro ⟨⟨p,rfl,ang,_⟩,ok⟩
    exact (r.glue h (ang ▸ p.sectors) (fun l hl => (p.internal l hl).2) ok).1

end Removal
end ConvexOrthogonal.Plane
