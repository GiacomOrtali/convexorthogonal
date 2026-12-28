import ConvexOrthogonal.SeriesParallel.SeriesChild

/-! §4.2, le:24. Forward construction at a series junction. Starting from
the two children, identify exactly their two occurrences of w and concatenate
the two pairs of sides. This constructs a PartialShape, including the dart
partitions, Euler identity, sector sums and every facial test. The additional
rotation system and geometric realization questions are separate. -/

namespace ConvexOrthogonal.Series
open PartialShape Join
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {w w' : PoleSpec (Dart E)} {a : PortRecord w} {b : PortRecord w'} {l r : Turn}

structure Gluing (p : PartialShape G) (q : PartialShape H)
    (a : PortRecord w) (b : PortRecord w') (l r : Turn) where
  A : Piece p p.left.start a
  B : Piece q q.right.start b
  sectors : a.Junction b l r
  disjoint : (G.edges ++ H.edges).Nodup
  kind : p.kind = q.kind

theorem gluing_exists (ha : p.MatchesAt p.left.start a) (hb : q.MatchesAt q.right.start b)
    (h : a.Compatible b) (outside : a.rest.Perm b.block)
    (edges : (G.edges ++ H.edges).Nodup) (kind : p.kind = q.kind) :
    ∃ l r, Nonempty (Gluing p q a b l r) := by
  obtain ⟨l,r,hj⟩ := h.junction outside
  obtain ⟨A⟩ := piece_exists ha (.inl rfl)
  obtain ⟨B⟩ := piece_exists hb (.inr rfl)
  exact ⟨l,r,⟨A,B,hj,edges,kind⟩⟩

namespace Gluing
variable (j : Gluing p q a b l r)

def graph : Plane E where
  edges := G.edges ++ H.edges
  vertices := (a.block ++ b.block) :: (j.A.others ++ j.B.others)
  outer := (p.right.linked q.right).darts ++ (q.left.linked p.left).darts
  inner := G.inner ++ H.inner

private theorem exchange {D : Type} (x y z u : List D) :
    (x ++ y ++ (z ++ u)).Perm (x ++ z ++ (y ++ u)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁ := y) (l₂ := z)).append_right u).append_left x)

theorem partitions : j.graph.Partitions := by
  refine ⟨j.disjoint, ?_, ?_⟩
  · have h := (exchange a.block b.block j.A.others.flatten j.B.others.flatten).trans
      (j.A.vertices.append j.B.vertices)
    simpa only [graph,List.flatten_cons,List.flatten_append,Plane.darts,List.flatMap_append] using h
  · have h := (exchange p.right.darts (q.right.darts ++ q.left.darts)
      (p.left.darts ++ G.inner.flatten) H.inner.flatten).trans (by
        simpa only [List.flatten_cons, p.cut, q.cut, List.append_assoc] using
          p.partition.walks.append q.partition.walks)
    simpa only [graph,List.flatten_cons,List.flatten_append,Plane.darts,List.flatMap_append,
      Side.linked_darts,List.append_assoc] using h

theorem euler : j.graph.vertices.length + j.graph.inner.length = j.graph.edges.length + 1 := by
  have := j.A.euler
  have := j.B.euler
  simp only [graph, List.length_cons, List.length_append]
  omega

variable [DecidableEq E]

/-- Selection by edge membership copies the bend word on *both* darts.
Only the sector preceding the first dart of either block is overwritten. -/
def shape (_j : Gluing p q a b l r) : Shape E where
  bends e := if e ∈ G.edges then p.shape.bends e else q.shape.bends e
  sector d := if d.1 ∈ G.edges then
      if d = p.left.start then l else p.shape.sector d
    else if d = q.right.start then r else q.shape.sector d

def angle (_j : Gluing p q a b l r) (d : Dart E) : Int :=
  if d.1 ∈ G.edges then
    if d = p.left.start then sectorSize l else p.angle d
  else if d = q.right.start then sectorSize r else q.angle d

theorem copyA : Copy p p.left.start j.shape j.angle l := by
  have hm := (Plane.mem_darts _ _).mp
    (j.A.vertices.mem_iff.mp (List.mem_append_left _ j.A.mem))
  exact ⟨fun e he => by simp [shape,he], fun x hx hn => by simp [angle,shape,hx,hn],
    by simp [angle,hm], by simp [shape,hm]⟩

theorem copyB : Copy q q.right.start j.shape j.angle r := by
  have disj (e) (he : e ∈ H.edges) : e ∉ G.edges :=
    fun h => (List.nodup_append.mp j.disjoint).2.2 _ h _ he rfl
  have hm := disj _ ((Plane.mem_darts _ _).mp
    (j.B.vertices.mem_iff.mp (List.mem_append_left _ j.B.mem)))
  exact ⟨fun e he => by simp [shape,disj e he],
    fun x hx hn => by simp [angle,shape,disj _ hx,hn],
    by simp [angle,hm], by simp [shape,hm]⟩

theorem vertex (v) (hv : v ∈ j.graph.vertices) : (v.map j.angle).sum = 4 := by
  rcases List.mem_cons.mp hv with rfl | h
  · rw [List.map_append, List.sum_append, j.copyA.block j.A, j.copyB.block j.B,
      ← PortRecord.ticks_cast l, ← PortRecord.ticks_cast r]
    have := j.sectors.balance.2.2.2
    omega
  rcases List.mem_append.mp h with h | h
  · exact j.copyA.vertex j.A h
  · exact j.copyB.vertex j.B h

theorem left_word :
    (q.left.linked p.left).word j.shape = path q.L l p.L := by
  rw [Side.linked_word, j.copyA.turn,
    (j.copyB.side j.B (.inl rfl)).1, (j.copyA.side j.A (.inl rfl)).1]
  rfl

theorem right_word :
    (p.right.linked q.right).word j.shape = path p.R r q.R := by
  rw [Side.linked_word, j.copyB.turn,
    (j.copyA.side j.A (.inr rfl)).1, (j.copyB.side j.B (.inr rfl)).1]
  rfl

/-- Only boundary admissibility remains to be tested. -/
def combined (hl : Admissible p.kind.left (path q.L l p.L))
    (hr : Admissible p.kind.right (path p.R r q.R)) : PartialShape j.graph where
  shape := j.shape
  angle := j.angle
  left := q.left.linked p.left
  right := p.right.linked q.right
  kind := p.kind
  partition := j.partitions
  euler := j.euler
  sectors := j.vertex
  sizes := by
    intro x hx
    rcases List.mem_append.mp ((Plane.mem_darts _ _).mp hx) with h | h
    · exact j.copyA.sizes x h
    · exact j.copyB.sizes x h
  internal := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact j.copyA.internal j.A h
    · exact j.copyB.internal j.B h
  cut := rfl
  left_measured := Side.linked_measured
    (j.copyB.side j.B (.inl rfl)).2 (j.copyA.side j.A (.inl rfl)).2
    (by rw [j.copyA.angle, j.copyA.turn])
  right_measured := Side.linked_measured
    (j.copyA.side j.A (.inr rfl)).2 (j.copyB.side j.B (.inr rfl)).2
    (by rw [j.copyB.angle, j.copyB.turn])
  left_ok := by rw [j.left_word]; exact hl
  right_ok := by rw [j.right_word]; exact hr

theorem cost : j.graph.cost j.shape = G.cost p.shape + H.cost q.shape := by
  have ca (e) (he : e ∈ G.edges) : (j.shape.bends e).length = (p.shape.bends e).length :=
    congrArg List.length (j.copyA.bends e he)
  have cb (e) (he : e ∈ H.edges) : (j.shape.bends e).length = (q.shape.bends e).length :=
    congrArg List.length (j.copyB.bends e he)
  simp only [Plane.cost, show j.graph.edges = G.edges ++ H.edges from rfl, List.map_append,
    List.sum_append, List.map_congr_left ca, List.map_congr_left cb]

variable {u v : PoleSpec (Dart E)}

/-- With distinct end poles, the records at u and v survive unaltered.
In particular the application to a prescribed parent state needs no
extra angle test at either end. -/
theorem state {s : State u v} {pu : PortRecord u} {pv : PortRecord v}
    (hu : p.MatchesAt p.right.start pu) (hv : q.MatchesAt q.left.start pv)
    (du : p.right.start ∉ a.block) (dv : q.left.start ∉ b.block)
    (hl : Admissible p.kind.left (path q.L l p.L))
    (hr : Admissible p.kind.right (path p.R r q.R))
    (sk : p.kind = s.kind) (su : pu = s.portU) (sv : pv = s.portV)
    (sl : summary (path q.L l p.L) = s.L) (sr : summary (path p.R r q.R) = s.R) :
    (j.combined hl hr).HasState s := by
  refine ⟨sk, (congrArg summary j.left_word).trans sl,
    (congrArg summary j.right_word).trans sr, ?_, ?_⟩
  · rw [← su]
    exact j.copyA.survives j.A du hu (j.combined hl hr) rfl
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  · rw [← sv]
    exact j.copyB.survives j.B dv hv (j.combined hl hr) rfl
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx))

end Gluing
end ConvexOrthogonal.Series

