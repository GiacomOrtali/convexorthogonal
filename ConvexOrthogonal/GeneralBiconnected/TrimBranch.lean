import ConvexOrthogonal.SeriesParallel.ParallelBranch
import ConvexOrthogonal.GeneralBiconnected.InheritWalk

/-! §4 le:22. Angular complement at a pole, without any condition
on the degree of the rest of the original graph. -/
namespace ConvexOrthogonal.Parallel.Branch
variable {E : Type} {G K : Plane E} {z : PartialShape K} {c : Branch G}

def InRow (K : Plane E) (A : Series.Branch G) : Prop :=
  ∃ l ∈ K.vertices, A.darts ⊆ l

def exposed (z : PartialShape K) (A : Series.Branch G) : Int :=
  4 - (A.tail.map z.angle).sum

theorem exposed_bounds (z : PartialShape K) (A : Series.Branch G) (row : InRow K A) :
    1 ≤ exposed z A ∧ exposed z A ≤ 4 := by
  obtain ⟨l,m,sub⟩ := row
  have pos (i) (hi : i ∈ l) := (z.sizes i
    (z.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨l,m,hi⟩))).1
  have nn (t : List (Dart E)) (ht : t ⊆ l) (x) (hx : x ∈ t.map z.angle) : 0 ≤ x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := pos i (ht hi)
    omega
  have nd := (List.nodup_append.mp
    (A.vertices.symm.nodup (Plane.darts_nodup _ A.partition.unique))).1
  obtain ⟨s,perm,sl⟩ := List.subperm_of_subset nd sub
  have le := (sl.map z.angle).sum_le_sum (nn l (fun _ h => h))
  rw [(perm.map z.angle).sum_eq,z.sectors _ m,Series.Branch.darts,List.map_cons,List.sum_cons] at le
  have := List.sum_nonneg (nn A.tail (fun _ h => sub (List.mem_cons_of_mem _ h)))
  have := pos A.d (sub List.mem_cons_self)
  unfold exposed
  omega

variable [DecidableEq E] {k : PairType}

def merge (c : Branch G) (z : PartialShape K) (i : Dart E) : Int :=
  if i = c.U.d then exposed z c.U else if i = c.V.d then exposed z c.V else z.angle i

omit [DecidableEq E] in
private theorem pole (A : Series.Branch G) (f : Dart E → Int)
    (first : f A.d = exposed z A) (same : ∀ i ∈ A.tail, f i = z.angle i) :
    ((A.before ++ A.after).map f).sum = 4 := by
  have e : A.tail.map f = A.tail.map z.angle := List.map_congr_left same
  have total : ((A.after ++ A.before).map f).sum = 4 := by
    rw [A.block,List.map_cons,List.sum_cons,first,e,exposed]
    omega
  rw [List.map_append,List.sum_append] at total ⊢
  omega

theorem Inside.totals (h : c.Inside z k) (l) (hl : l ∈ G.vertices) :
    (l.map (c.merge z)).sum = 4 := by
  rcases List.mem_cons.mp (c.U.split.mem_iff.mp hl) with rfl | hl
  · apply pole (z:=z) _ _ (by simp [merge])
    intro i hi
    have ne := c.disjoint _ (List.mem_cons_of_mem _ hi) _ List.mem_cons_self
    simp [merge,(c.U.tail_fact hi).2,ne]
  rcases List.mem_cons.mp (c.split.mem_iff.mp hl) with rfl | hl
  · apply pole (z:=z) _ _ (by simp [merge,c.different.symm])
    intro i hi
    have ne := (c.disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ hi)).symm
    simp [merge,(c.V.tail_fact hi).2,ne]
  have same : l.map (c.merge z) = l.map z.angle := by
    apply List.map_congr_left
    intro i hi
    have ne := c.other hl hi
    simp [merge,ne.1,ne.2]
  rw [same,z.sectors _ (h.vertices hl)]

def trim (h : c.Inside z k) (u : InRow K c.U) (v : InRow K c.V) : PartialShape G where
  shape := z.shape
  angle := c.merge z
  left := c.left
  right := c.right
  kind := k
  partition := c.U.partition
  euler := c.U.euler
  sectors := h.totals
  sizes := by
    intro i hi
    have := z.sizes i ((Plane.mem_darts _ _).mpr (h.edges ((Plane.mem_darts _ _).mp hi)))
    have := exposed_bounds z c.U u
    have := exposed_bounds z c.V v
    unfold merge
    split
    · omega
    split <;> omega
  internal := by
    intro l hl
    obtain ⟨hm,hf⟩ := z.internal l (h.inner hl)
    refine ⟨?_,hf⟩
    intro i hi
    have ne := c.rest (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨l,hl,hi⟩)))
    simp [merge,ne.1,ne.2,hm i hi]
  cut := by rw [← c.rightU,← c.leftU]; exact c.U.cut
  left_measured := by
    intro i hi
    have ne := c.rest (List.mem_append_right _ (List.mem_append_left _ hi))
    simp [merge,ne.1,ne.2,h.measuredL i hi]
  right_measured := by
    intro i hi
    have ne := c.rest (List.mem_append_left _ hi)
    simp [merge,ne.1,ne.2,h.measuredR i hi]
  left_ok := h.left
  right_ok := h.right

end ConvexOrthogonal.Parallel.Branch
