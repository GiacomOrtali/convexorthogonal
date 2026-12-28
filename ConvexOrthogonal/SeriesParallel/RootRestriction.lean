import ConvexOrthogonal.SeriesParallel.Splice
import ConvexOrthogonal.SeriesParallel.Joins

/-! §4.1 `le:22`, §4.4 `le:27` and §5.1 `le:three-cap-root`.
The original sector at the first dart on each side does not become a
letter of the new side. Instead, it is added to the adjacent sector at
the same pole. The two original face words are recovered, up to cyclic
shifts, by the closure test of Join. -/

namespace ConvexOrthogonal

theorem Join.Closed.rotate {t : PathType} {x y : Word} (h : Closed t (x ++ y)) :
    Closed t (y ++ x) := by
  refine ⟨?_,(cyclicNoPair_rotate _ _ _).mp h.2⟩
  rw [rot_append, Int.add_comm, ← rot_append]
  exact h.1

namespace Plane
variable {E : Type} {G : Plane E} {d : Dart E} {s : Shape E}

theorem After.segment {l : List (Dart E)} {p : Side E} (h : After l d p.darts) :
    CyclicFactor p.darts l := by
  obtain ⟨a,b,rfl,he⟩ := h
  refine ⟨a ++ [d], b, by simp, ?_⟩
  rw [← List.append_assoc, ← he]
  exact List.infix_append_left

theorem After.admissible {l : List (Dart E)} {p : Side E} {t : PathType}
    (h : After l d p.darts) (hw : Join.Closed t (s.boundary l)) :
    Admissible t (p.word s) :=
  (Side.inherit_cyclic h.segment ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hw.2 hw.1).2.1

theorem After.close {l : List (Dart E)} {p : Side E} {t : PathType}
    (h : After l d p.darts) (hw : Join.Closed t (s.boundary l)) :
    Join.Closed t (Join.face (s.turns d) (s.sector p.start) (p.word s) (s.sector d)) := by
  obtain ⟨a,b,rfl,he⟩ := h
  have ha : Join.Closed t ((s.boundary a ++ (s.sector d).toList) ++
      (s.turns d ++ s.boundary b)) := by
    simpa [Shape.boundary, Shape.chunk, List.append_assoc] using hw
  have hp : (s.sector p.start).toList ++ p.word s = s.boundary b ++ s.boundary a := by
    rw [← Shape.boundary_append, ← he]
    simp [Side.word, Side.darts, Shape.boundary, Shape.chunk]
  unfold Join.face Join.path
  rw [List.append_assoc (s.turns d),hp]
  simpa only [List.append_assoc] using ha.rotate

namespace Removal
variable (r : Removal G d)

theorem outer_closed (hc : G.Convex s) : Join.Closed .O (s.boundary G.outer) :=
  hc.2 (.O,G.outer) (by simp [faces])

theorem inner_closed (hc : G.Convex s) : Join.Closed .I (s.boundary r.face) :=
  hc.2 (.I,r.face) (by
    have := r.fs.mem_iff.mpr (show r.face ∈ r.face :: r.inner by simp)
    simp [faces,this])

def edgeSides (s : Shape E) (d : Dart E) : Join.Sides := ⟨s.turns d,s.turns d.twin⟩
def otherSides (s : Shape E) : Join.Sides := ⟨r.L.word s,r.R.word s⟩

include r in
/-- Both sides of the deleted real edge pass the linear tests. Its outer
word is allowed four caps. -/
theorem edge_admissible (hc : G.Convex s) :
    Admissible .O (s.turns d) ∧ Admissible .I (s.turns d.twin) := by
  have single {l : List (Dart E)} {x : Dart E} {t : PathType} (hx : x ∈ l)
      (hw : Join.Closed t (s.boundary l)) : Admissible t (s.turns x) := by
    let p : Side E := ⟨x,[]⟩
    obtain ⟨a,b,he⟩ := List.mem_iff_append.mp hx
    have hi : CyclicFactor p.darts l :=
      ⟨[],l,rfl,by rw [List.append_nil]; exact ⟨a,b,by simp [he,p,Side.darts]⟩⟩
    have h := (Side.inherit_cyclic hi (z := s) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hw.2 hw.1).2.1
    simpa [p,Side.word,Shape.boundary] using h
  exact ⟨single r.outerCut.mem (outer_closed hc), single r.innerCut.mem (r.inner_closed hc)⟩

/-- `le:27` in the direction from a drawing to two accepted face tests.
The pair order is the real edge, then its complement. -/
theorem closure (hc : G.Convex s) :
    Join.closure (edgeSides s d) (r.otherSides s) (s.sector d.twin) (s.sector r.L.start)
      (s.sector r.R.start) (s.sector d) := by
  refine ⟨r.innerCut.close (r.inner_closed hc), ?_⟩
  have hh := r.outerCut.close (outer_closed hc)
  change Join.Closed .O (Join.face (r.R.word s) (s.sector d)
    (s.turns d) (s.sector r.R.start))
  unfold Join.face Join.path at hh ⊢
  rw [List.append_assoc (s.turns d ++ _)] at hh
  rw [List.append_assoc (r.R.word s ++ _)]
  exact hh.rotate

variable [DecidableEq E]

/-- Restriction to G minus the designated real edge. The original turn data
are retained. The corrected angle function accounts for the two merged
sectors, including the case in which a merged sector has size four. -/
def restrict (h : G.Partitions) (hc : G.Convex s)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    PartialShape r.graph where
  shape := s
  angle := r.angle s
  left := r.L
  right := r.R
  kind := .IO
  partition := r.partitions h
  euler := r.euler euler
  sectors := r.sectors h hc
  sizes := fun x _ => r.sizes h hc x
  internal := by
    intro l hl
    have hm : l ∈ G.inner := r.fs.mem_iff.mpr (List.mem_cons_of_mem _ hl)
    have hw : Join.Closed .I (s.boundary l) := hc.2 (.I,l) (by simp [faces,hm])
    refine ⟨?_,hw⟩
    intro x hx
    exact r.unchanged s ((r.walk_distinct h).2 x
      (List.mem_append.mpr (.inr (List.mem_flatten.mpr ⟨l,hl,hx⟩))))
  cut := rfl
  left_measured := fun x hx => r.unchanged s ((r.walk_distinct h).2 x (by simp [hx]))
  right_measured := fun x hx => r.unchanged s ((r.walk_distinct h).2 x (by simp [hx]))
  left_ok := r.innerCut.admissible (r.inner_closed hc)
  right_ok := r.outerCut.admissible (outer_closed hc)

/-- Choose a real outer dart whose removal yields an IO partial shape with
at most three caps on R, preserving the total cost at closure. -/
theorem three_cap_restriction (h : G.Partitions) (hf : G.FollowsRotation)
    (hn : G.Loopless) (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (hc : G.Convex s) (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ d ∈ G.outer, ∃ r : Removal G d, d.1 ∈ G.edges ∧
      (r.restrict h hc euler).kind = .IO ∧ caps (r.restrict h hc euler).R ≤ 3 ∧
      Join.closure (edgeSides s d) (r.otherSides s) (s.sector d.twin) (s.sector r.L.start)
        (s.sector r.R.start) (s.sector d) ∧
      G.cost s = (s.bends d.1).length + r.graph.cost (r.restrict h hc euler).shape := by
  obtain ⟨a,b,d,he,hd,hb⟩ := ThreeCaps.root_dart (h.incidences degree orient) hc
  obtain ⟨r,hr⟩ := removal_at h hf hn orient a b he
  have hw : List.IsInfix (r.R.word s) (s.boundary (b ++ a)) :=
    Side.in_boundary (u := r.R) (by rw [hr]; exact List.infix_refl _)
  exact ⟨d,r.outerCut.mem,r,hd,rfl,(hb _ hw).2,r.closure hc,r.cost s⟩

end Removal
end Plane
end ConvexOrthogonal

