import ConvexOrthogonal.GeneralBiconnected.LensBoundary

/-! §5.2, le:intrinsic-lens. Follow the first path from a degree-one
pole. A pair of complementary angles permits one more step. Otherwise
the two incident sectors leave room at a branch. Both directions of
each traversed edge are read from the same bend assignment. -/
namespace ConvexOrthogonal.Lens.Boundary
open Chain Chain.Assignment
variable {E : Type} {G : Plane E} {p : PartialShape G} {i : Side E}
  {d e : Dart E} {ds : List (Dart E)}

/-- Start with a dart d and read the outer walk through the opposite
pole and back to the twin of d. The intermediate slice can shrink at
both ends. The marked opposite pole must have no other occurrence. -/
structure Sweep (p : PartialShape G) (i : Side E) (d : Dart E) (ds : List (Dart E)) : Prop where
  trace : Route.Along G.Successor (d :: ds ++ i.darts)
  inside : (d :: ds ++ i.darts) ⊆ G.outer
  distinct : (d :: ds ++ i.darts).Nodup
  last : i.darts.getLast? = some d.twin
  measI : i.measured p.shape p.angle
  measO : ∀ x ∈ ds, p.angle x = sectorSize (p.shape.sector x)
  limit : ∀ v ∈ G.vertices, i.start ∈ v → ∀ x ∈ v, x ∉ (d :: ds ++ i.rest)
  current : ¬Bad G d
  target : ∃ x ∈ d :: ds ++ i.darts, Bad G x

theorem twin_turns (s : Shape E) (d : Dart E) :
    s.turns d.twin = bar (s.turns d) := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [Shape.turns,Dart.twin]

theorem last_step (h : Sweep p i d []) : False := by
  have tr : Route.Along G.Successor (d :: i.start :: i.rest) := h.trace
  obtain ⟨v,hv,step⟩ := tr.first
  have m := next_mem step
  have last : d.twin ∈ i.darts := List.mem_of_mem_getLast? h.last
  have out := h.limit v hv m.2 _ m.1
  have same : d.twin = i.start := (List.mem_cons.mp last).resolve_right
    (fun hx => out (List.mem_cons_of_mem _ hx))
  rw [same] at step
  have hv' := self_next (nodup p.partition hv) step
  have empty : i.rest = [] := by
    by_cases he : i.rest = []
    · exact he
    have hl := h.last
    rw [Side.darts,List.getLast?_cons_of_ne_nil he] at hl
    exact False.elim (out (List.mem_cons_of_mem _ (List.mem_of_mem_getLast? hl)))
  obtain ⟨x,hx,bad⟩ := h.target
  simp [Side.darts,empty] at hx
  rcases hx with rfl | rfl
  · exact h.current bad
  · apply not_bad p.partition hv m.2 _ _ _ bad
    · rw [hv']
      exact fun _ hx => h.inside (by simp [Side.darts,List.mem_singleton.mp hx])
    · simp [hv']
    · have he : i.start.twin = d := by rw [← same]; simp [Dart.twin]
      rw [he]; exact h.inside List.mem_cons_self

theorem split_in (h : Sweep p i d (e :: ds)) :
    ∃ ys, i.rest = ys ++ [d.twin] := by
  apply List.getLast?_eq_some_iff.mp
  have ne : i.rest ≠ [] := by
    intro he
    have last := h.last
    rw [Side.darts,he] at last
    have hs : i.start = d.twin := Option.some.inj last
    obtain ⟨v,hv,step⟩ := h.trace.first
    have m := next_mem step
    exact h.limit v hv (hs.symm ▸ m.1) e m.2 (by simp)
  have last := h.last
  rwa [Side.darts,List.getLast?_cons_of_ne_nil ne] at last

private theorem strip_trace {P : Dart E → Dart E → Prop} {l : List (Dart E)}
    (h : Route.Along P (d :: (l ++ [e]))) : Route.Along P l :=
  h.tail.infix List.infix_append_left

theorem shrink (h : Sweep p i d (e :: ds)) (j : Side E)
    (start : j.start = i.start) (end' : i.rest = j.rest ++ [d.twin])
    {v} (hv : v ∈ G.vertices) (pair : v.Perm [d.twin,e]) : Sweep p j e ds := by
  have hi : i.darts = j.darts ++ [d.twin] := by simp [Side.darts,start,end']
  have eq : d :: (e :: ds) ++ i.darts = d :: ((e :: ds ++ j.darts) ++ [d.twin]) := by
    simp [hi]
  have sub : (e :: ds ++ j.darts) ⊆ G.outer := by
    intro x hx
    apply h.inside
    rw [eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  obtain ⟨x,last⟩ : ∃ x, j.darts.getLast? = some x :=
    ⟨_,List.getLast?_eq_some_getLast (by simp [Side.darts])⟩
  have adj : G.Successor x d.twin := by
    apply h.trace
    obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨(d :: e :: ds) ++ s,[],by simp [hi,hs]⟩
  obtain ⟨w,hw,step⟩ := adj
  have hd : d.twin ∈ v := pair.mem_iff.mpr (by simp)
  have he : e ∈ v := pair.mem_iff.mpr (by simp)
  obtain rfl := unique p.partition hv hw hd (next_mem step).2
  have hx : x.twin = e := by
    have hm := pair.mem_iff.mp (next_mem step).1
    simp at hm
    rcases hm with heq | heq
    · rw [heq] at step
      have hh := self_next (nodup p.partition hv) step
      have len := pair.length_eq
      simp [hh] at len
    · exact heq
  have eqx : x = e.twin := by rw [← hx]; simp [Dart.twin]
  rw [eqx] at last
  have hdt : d.twin ∈ G.outer := h.inside (by simp [hi])
  have het : e.twin ∈ G.outer := sub (List.mem_append_right _ (List.mem_of_mem_getLast? last))
  have hs : v ⊆ G.outer := by
    intro y hy
    have hm := pair.mem_iff.mp hy
    simp at hm
    rcases hm with rfl | rfl
    · exact hdt
    · exact sub List.mem_cons_self
  have len : v.length ≤ 2 := Nat.le_of_eq pair.length_eq
  refine ⟨strip_trace (eq ▸ h.trace),sub,?_,last,?_,fun y hy => h.measO y (by simp [hy]),
    ?_,not_bad p.partition hv he hs len het,?_⟩
  · have nd := h.distinct
    rw [eq] at nd
    exact (List.nodup_append.mp (List.nodup_cons.mp nd).2).1
  · exact fun y hy => h.measI y (by simp [end',hy])
  · intro l hl hy y hy' hm
    apply h.limit l hl (start ▸ hy) y hy'
    rw [end']
    simpa only [List.append_assoc,List.cons_append] using
      (List.mem_cons_of_mem d (List.mem_append_left [d.twin] hm))
  · obtain ⟨y,hy,bad⟩ := h.target
    rw [eq,List.mem_cons,List.mem_append,List.mem_singleton] at hy
    rcases hy with rfl | h' | rfl
    · exact False.elim (h.current bad)
    · exact ⟨y,h',bad⟩
    · have ht : d.twin.twin ∈ G.outer := by
        simpa [Dart.twin] using h.inside List.mem_cons_self
      exact False.elim (not_bad p.partition hv hd hs len ht bad)

/-- Extract the actual assignment of the stem, including bends, internal
vertex sectors in both directions, and its two terminal sectors. -/
theorem extract (h : Sweep p i d ds) :
    ∃ (B : Branch) (pre post : Word),
      i.word p.shape = pre ++ B.incoming ∧
      (Side.mk d ds).word p.shape = B.outgoing ++ post := by
  induction ds generalizing i d with
  | nil => exact False.elim (last_step h)
  | cons e ds ih =>
    obtain ⟨ys,hys⟩ := split_in h
    let j : Side E := ⟨i.start,ys⟩
    obtain ⟨v,hv,step⟩ := h.trace.first
    have ⟨hd,he⟩ := next_mem step
    have ne : d.twin ≠ e := by
      have nd := (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).1
      intro eq
      exact nd (List.mem_append_right _ (eq ▸ (List.mem_of_mem_getLast? h.last)))
    have ai := h.measI d.twin (by simp [hys])
    have ao := h.measO e List.mem_cons_self
    have wi : i.word p.shape =
        j.word p.shape ++ (p.shape.sector d.twin).toList ++ bar (p.shape.turns d) := by
      simp [Side.word,j,hys,Shape.boundary,Shape.chunk,twin_turns]
    have wo : (Side.mk d (e :: ds)).word p.shape =
        p.shape.turns d ++ (p.shape.sector e).toList ++ (Side.mk e ds).word p.shape := by
      simp [Side.word,Shape.boundary,Shape.chunk]
    rcases room_or_pair p hv hd he ne with room | ⟨angles,pair⟩
    · rw [ai,ao] at room
      let B : Branch := ⟨.last (p.shape.turns d),p.shape.sector d.twin,p.shape.sector e,
        trivial,room⟩
      refine ⟨B,j.word p.shape,(Side.mk e ds).word p.shape,?_,wo⟩
      simpa only [B,Branch.incoming,right,List.append_assoc] using wi
    · obtain ⟨B,pre,post,hi,ho⟩ := ih (shrink h j rfl hys hv pair)
      rw [ai,ao,Int.add_comm] at angles
      let C : Branch := ⟨.step (p.shape.turns d) (p.shape.sector e)
        (p.shape.sector d.twin) B.path,B.a,B.b,⟨angles,B.valid⟩,B.room⟩
      refine ⟨C,pre,post,?_,?_⟩
      · rw [wi,hi]; simp [C,Branch.incoming,right]
      · rw [wo,ho]; simp [C,Branch.outgoing,left]

end ConvexOrthogonal.Lens.Boundary

