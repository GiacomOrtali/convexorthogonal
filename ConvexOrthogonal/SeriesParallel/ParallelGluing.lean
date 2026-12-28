import ConvexOrthogonal.SeriesParallel.ParallelChild

/-! §4.3, le:25. Identify the two pairs of poles, preserve the internal
vertices and faces, and partition the two outer walks into two new walks.
The sector indexed by a dart precedes it. Thus the new inner angles are
on the first darts of A's right and B's left side, respectively. -/
namespace ConvexOrthogonal.Parallel
open Join PartialShape PortRecord
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {tu tv : Turn}

private theorem block_sum {d} {a : PortRecord u} {f : Dart E → Int}
    (h : p.MatchesAt d a) (keep : ∀ i ∈ a.block.drop 1, f i = p.angle i) :
    (a.block.map f).sum = f d + 4 - a.alpha := by
  obtain ⟨⟨head,m,n,hm,eq⟩,_,alpha⟩ := h.spec
  have total : (a.block.map p.angle).sum = 4 := by
    have := p.sectors (m ++ n) hm
    rw [← eq,List.map_append,List.sum_append]
    rw [List.map_append,List.sum_append] at this
    omega
  obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp head
  rw [e] at keep
  have he : l.map f = l.map p.angle := List.map_congr_left keep
  rw [e,List.map_cons,List.sum_cons] at total ⊢
  rw [he]
  omega

structure Merged (c : PortRecord u) (d : Dart E) (f : Dart E → Int) : Prop where
  head : c.block.head? = some d
  sum : (c.block.map f).sum = 4
  matchInside : c.insideSectors = (c.block.drop 1).map (fun i => (f i).toNat)
  matchOuter : c.alpha = (f d).toNat

theorem Merged.matches {c : PortRecord u} {d f} (h : Merged c d f)
    (parent : PartialShape G) (eq : parent.angle = f) (hv : c.block ∈ G.vertices) :
    parent.MatchesAt d c := by
  subst f
  exact ⟨c.block,⟨h.head,[],c.block,hv,List.append_nil _⟩,rfl,h.matchInside,h.matchOuter⟩

theorem merge {a : PortRecord ua} {b : PortRecord ub} {c : PortRecord u}
    {d e} {f : Dart E → Int} (h : a.Parallel b c tu) (ha : p.MatchesAt d a) (hb : q.MatchesAt e b)
    (ka : ∀ i ∈ a.block.drop 1, f i = p.angle i) (kb : ∀ i ∈ b.block.drop 1, f i = q.angle i)
    (fa : f d = c.alpha) (fb : f e = sectorSize tu) : Merged c d f := by
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp ha.spec.1.1
  obtain ⟨m,hm⟩ := List.head?_eq_some_iff.mp hb.spec.1.1
  refine ⟨by rw [h.blocks,hl]; rfl,?_,?_,by rw [fa]; simp⟩
  · rw [h.blocks,List.map_append,List.sum_append,block_sum ha ka,block_sum hb kb,
      fa,fb,← ticks_cast tu]
    have := h.balance
    omega
  · have ea : a.insideSectors = (a.block.drop 1).map (fun i => (f i).toNat) :=
      ha.spec.2.1.trans (List.map_congr_left fun i hi => congrArg Int.toNat (ka i hi).symm)
    have eb : b.insideSectors = (b.block.drop 1).map (fun i => (f i).toNat) :=
      hb.spec.2.1.trans (List.map_congr_left fun i hi => congrArg Int.toNat (kb i hi).symm)
    simp [h.inside,ea,eb,h.blocks,hl,hm,fb,ticks]

structure Gluing (p : PartialShape G) (q : PartialShape H)
    (x : State ua va) (y : State ub vb) (s : State u v) (tu tv : Turn) where
  A : Child p x.portU x.portV
  B : Child q y.portU y.portV
  atU : y.portU.Parallel x.portU s.portU tu
  atV : x.portV.Parallel y.portV s.portV tv
  disjoint : (G.edges ++ H.edges).Nodup

namespace Gluing
variable (j : Gluing p q x y s tu tv)

def graph : Plane E where
  edges := G.edges ++ H.edges
  vertices := s.portU.block :: s.portV.block :: (j.A.others ++ j.B.others)
  outer := q.right.darts ++ p.left.darts
  inner := (p.right.darts ++ q.left.darts) :: (G.inner ++ H.inner)

private theorem exchange {D : Type} (a b c d : List D) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a)

private theorem across {D : Type} (a b c d : List D) :
    ((a ++ b) ++ (c ++ d)).Perm ((c ++ b) ++ (a ++ d)) := by
  have ht : (a ++ (b ++ c)).Perm ((c ++ b) ++ a) :=
    List.perm_append_comm.trans (List.perm_append_comm.append_right _)
  simpa only [List.append_assoc] using ht.append_right d

theorem partitions : j.graph.Partitions := by
  refine ⟨j.disjoint,?_,?_⟩
  · have hu : (s.portU.block ++ s.portV.block).Perm
        ((x.portU.block ++ x.portV.block) ++ (y.portU.block ++ y.portV.block)) := by
      rw [j.atU.blocks,j.atV.blocks]
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := y.portU.block)
          (l₂ := x.portU.block ++ x.portV.block)).append_right y.portV.block
    have h := (hu.append_right (j.A.others.flatten ++ j.B.others.flatten)).trans
      ((exchange _ _ _ _).trans (j.A.vertices.append j.B.vertices))
    simpa only [graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h
  · have hm := across q.right.darts p.left.darts p.right.darts q.left.darts
    have h := (hm.append_right (G.inner.flatten ++ H.inner.flatten)).trans
      ((exchange _ _ _ _).trans (by
        simpa only [List.flatten_cons,p.cut,q.cut] using p.partition.walks.append q.partition.walks))
    simpa only [graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h

theorem euler : j.graph.vertices.length + j.graph.inner.length = j.graph.edges.length + 1 := by
  have := j.A.euler
  have := j.B.euler
  simp only [graph,List.length_cons,List.length_append]
  omega

variable [DecidableEq E]

def shape (_j : Gluing p q x y s tu tv) : Shape E where
  bends e := if e ∈ G.edges then p.shape.bends e else q.shape.bends e
  sector d := if d.1 ∈ G.edges then
      if d = p.right.start then tu else p.shape.sector d
    else if d = q.left.start then tv else q.shape.sector d

def angle (_j : Gluing p q x y s tu tv) (d : Dart E) : Int :=
  if d.1 ∈ G.edges then
    if d = p.right.start then sectorSize tu
    else if d = p.left.start then s.portV.alpha else p.angle d
  else
    if d = q.left.start then sectorSize tv
    else if d = q.right.start then s.portU.alpha else q.angle d

omit [DecidableEq E] in
include j in
theorem other (e : E) (he : e ∈ H.edges) : e ∉ G.edges :=
  fun h => (List.nodup_append.mp j.disjoint).2.2 _ h _ he rfl

theorem copyA : Copy p j.shape j.angle :=
  ⟨fun _ he => by simp [shape,he],fun _ he hu hv => by simp [shape,angle,he,hu,hv]⟩

theorem copyB : Copy q j.shape j.angle :=
  ⟨fun _ he => by simp [shape,j.other _ he],
    fun _ he hu hv => by simp [shape,angle,j.other _ he,hu,hv]⟩

theorem atA : j.angle p.right.start = sectorSize tu ∧ j.shape.sector p.right.start = tu ∧
    j.angle p.left.start = s.portV.alpha := by
  have hu := (Plane.mem_darts _ _).mp
    (j.A.U.vertices.mem_iff.mp (List.mem_append_left _ j.A.U.mem))
  have hv := (Plane.mem_darts _ _).mp
    (j.A.V.vertices.mem_iff.mp (List.mem_append_left _ j.A.V.mem))
  have neq := (j.A.distinct _ j.A.U.mem _ j.A.V.mem).symm
  simp [angle,shape,hu,hv,neq]

theorem atB : j.angle q.left.start = sectorSize tv ∧ j.shape.sector q.left.start = tv ∧
    j.angle q.right.start = s.portU.alpha := by
  have hu := j.other _ ((Plane.mem_darts _ _).mp
    (j.B.U.vertices.mem_iff.mp (List.mem_append_left _ j.B.U.mem)))
  have hv := j.other _ ((Plane.mem_darts _ _).mp
    (j.B.V.vertices.mem_iff.mp (List.mem_append_left _ j.B.V.mem)))
  have neq := j.B.distinct _ j.B.U.mem _ j.B.V.mem
  simp [angle,shape,hu,hv,neq]

theorem mergedU : Merged s.portU q.right.start j.angle :=
  merge j.atU j.B.U.matchesAt j.A.U.matchesAt (j.copyB.inside j.B).1
    (j.copyA.inside j.A).1 j.atB.2.2 j.atA.1

theorem mergedV : Merged s.portV p.left.start j.angle :=
  merge j.atV j.A.V.matchesAt j.B.V.matchesAt (j.copyA.inside j.A).2
    (j.copyB.inside j.B).2 j.atA.2.2 j.atB.1

theorem vertex (l) (hl : l ∈ j.graph.vertices) : (l.map j.angle).sum = 4 := by
  rcases List.mem_cons.mp hl with rfl | hl
  · exact j.mergedU.sum
  rcases List.mem_cons.mp hl with rfl | hl
  · exact j.mergedV.sum
  rcases List.mem_append.mp hl with h | h
  · exact j.copyA.vertex j.A h
  · exact j.copyB.vertex j.B h

theorem cost : j.graph.cost j.shape = G.cost p.shape + H.cost q.shape := by
  have ca (e) (he : e ∈ G.edges) : (j.shape.bends e).length = (p.shape.bends e).length :=
    congrArg List.length (j.copyA.bends e he)
  have cb (e) (he : e ∈ H.edges) : (j.shape.bends e).length = (q.shape.bends e).length :=
    congrArg List.length (j.copyB.bends e he)
  simp only [Plane.cost,show j.graph.edges = G.edges ++ H.edges from rfl,List.map_append,
    List.sum_append,List.map_congr_left ca,List.map_congr_left cb]

end Gluing
end ConvexOrthogonal.Parallel
