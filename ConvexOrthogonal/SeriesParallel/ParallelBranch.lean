import ConvexOrthogonal.SeriesParallel.ParallelCut

/-!
# §4.3, le:25. Restricting the assignment to a single parallel child

Angles at the two cuts are recomputed by absorbing the complementary
block. The actual sector and bend functions are inherited unchanged.
-/
namespace ConvexOrthogonal.Parallel.Branch
open PartialShape
variable {E : Type} {G K : Plane E} {u v : PoleSpec (Dart E)}
  {a : PortRecord u} {b : PortRecord v} {z : PartialShape K} {c : Branch G}

theorem vertices (c : Branch G) :
    ((c.U.darts ++ c.V.darts) ++ c.others.flatten).Perm (Plane.darts G.edges) := by
  have hh := c.split.flatten
  rw [List.flatten_cons] at hh
  have hv : (c.V.darts ++ c.others.flatten).Perm c.U.others.flatten := by
    rw [Series.Branch.darts,← c.V.block]
    exact (List.perm_append_comm.append_right _).trans hh.symm
  rw [List.append_assoc]
  exact (hv.append_left c.U.darts).trans c.U.vertices

theorem nodup (c : Branch G) :
    ((c.U.darts ++ c.V.darts) ++ c.others.flatten).Nodup :=
  c.vertices.symm.nodup (Plane.darts_nodup _ c.U.partition.unique)

theorem disjoint (c : Branch G) : ∀ i ∈ c.U.darts, ∀ j ∈ c.V.darts, i ≠ j :=
  (List.nodup_append.mp (List.nodup_append.mp c.nodup).1).2.2

theorem different (c : Branch G) : c.U.d ≠ c.V.d :=
  c.disjoint _ List.mem_cons_self _ List.mem_cons_self

theorem outside (c : Branch G) : c.left.start ∉ c.U.darts := by
  rw [← c.startV]
  exact fun h => c.disjoint _ h _ List.mem_cons_self rfl

theorem other (c : Branch G) {l} (hl : l ∈ c.others) {i} (hi : i ∈ l) :
    i ≠ c.U.d ∧ i ≠ c.V.d := by
  have dis := (List.nodup_append.mp c.nodup).2.2
  have hm := List.mem_flatten.mpr ⟨l,hl,hi⟩
  exact ⟨(dis _ (List.mem_append_left _ List.mem_cons_self) _ hm).symm,
    (dis _ (List.mem_append_right _ List.mem_cons_self) _ hm).symm⟩

theorem rest (c : Branch G) {i} (hi : i ∈ c.right.rest ++ (c.left.rest ++ G.inner.flatten)) :
    i ≠ c.U.d ∧ i ≠ c.V.d := by
  constructor
  · apply c.U.unchanged
    rwa [c.rightU,c.leftU]
  · apply c.V.unchanged
    rwa [c.rightV,c.leftV]

/-- Obligations for a side pair and a parent assignment. The new face
will supply one of the two admissibility and one of the two measurement
conditions, depending on the position of the child. -/
structure Inside (c : Branch G) (z : PartialShape K) (k : PairType) : Prop where
  edges : G.edges ⊆ K.edges
  vertices : c.others ⊆ K.vertices
  inner : G.inner ⊆ K.inner
  left : Admissible k.left (c.left.word z.shape)
  right : Admissible k.right (c.right.word z.shape)
  measuredL : c.left.measured z.shape z.angle
  measuredR : c.right.measured z.shape z.angle

private theorem pole_total (A : Series.Branch G) (a : PortRecord u) (f : Dart E → Int)
    (edges : G.edges ⊆ K.edges) (hi : a.insideSectors = z.angles A.tail)
    (first : f A.d = a.alpha) (same : ∀ i ∈ A.tail, f i = z.angle i) :
    ((A.before ++ A.after).map f).sum = 4 := by
  have sum (l : List (Dart E)) (hl : l ⊆ A.tail) :
      (l.map f).sum = ((z.angles l).sum : Int) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := hl List.mem_cons_self
      have hp := z.sizes i ((Plane.mem_darts _ _).mpr (edges (A.tail_fact hi).1))
      specialize ih (fun _ hx => hl (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons, same i hi,ih]
      simp only [angles,List.map_cons,List.sum_cons,Int.natCast_add]
      omega
  have total : ((A.after ++ A.before).map f).sum = 4 := by
    rw [A.block,List.map_cons,List.sum_cons,first,sum A.tail (fun _ h => h),← hi]
    have := a.inside_add_alpha
    omega
  rw [List.map_append,List.sum_append] at total ⊢
  omega

variable [DecidableEq E] {k : PairType}
def change (c : Branch G) (z : PartialShape K) (a : PortRecord u) (b : PortRecord v)
    (i : Dart E) : Int :=
  if i = c.U.d then a.alpha else if i = c.V.d then b.alpha else z.angle i

theorem tails (c : Branch G) (z : PartialShape K) (a : PortRecord u) (b : PortRecord v) :
    (∀ i ∈ c.U.tail, c.change z a b i = z.angle i) ∧
    (∀ i ∈ c.V.tail, c.change z a b i = z.angle i) := by
  constructor
  · intro i hi
    have ne := c.disjoint _ (List.mem_cons_of_mem _ hi) _ List.mem_cons_self
    simp [change,(c.U.tail_fact hi).2,ne]
  · intro i hi
    have ne := (c.disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ hi)).symm
    simp [change,(c.V.tail_fact hi).2,ne]

theorem Inside.sectors (h : c.Inside z k) (hu : a.insideSectors = z.angles c.U.tail)
    (hv : b.insideSectors = z.angles c.V.tail) (l) (hl : l ∈ G.vertices) :
    (l.map (c.change z a b)).sum = 4 := by
  rcases List.mem_cons.mp (c.U.split.mem_iff.mp hl) with rfl | hl
  · exact pole_total _ a _ h.edges hu (by simp [change]) (c.tails z a b).1
  rcases List.mem_cons.mp (c.split.mem_iff.mp hl) with rfl | hl
  · exact pole_total _ b _ h.edges hv (by simp [change,c.different.symm]) (c.tails z a b).2
  have same : l.map (c.change z a b) = l.map z.angle := by
    apply List.map_congr_left
    intro i hi
    have ne := c.other hl hi
    simp [change,ne.1,ne.2]
  rw [same,z.sectors _ (h.vertices hl)]

def restrict (h : c.Inside z k) (hu : a.insideSectors = z.angles c.U.tail)
    (hv : b.insideSectors = z.angles c.V.tail) : PartialShape G where
  shape := z.shape
  angle := c.change z a b
  left := c.left
  right := c.right
  kind := k
  partition := c.U.partition
  euler := c.U.euler
  sectors := h.sectors hu hv
  sizes := by
    intro i hi
    have := z.sizes i ((Plane.mem_darts _ _).mpr (h.edges ((Plane.mem_darts _ _).mp hi)))
    have := a.degree_lower
    have := b.degree_lower
    have := a.alpha_le_four
    have := b.alpha_le_four
    unfold change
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
    simp [change,ne.1,ne.2,hm i hi]
  cut := by rw [← c.rightU,← c.leftU]; exact c.U.cut
  left_measured := by
    intro i hi
    have ne := c.rest (List.mem_append_right _ (List.mem_append_left _ hi))
    simp [change,ne.1,ne.2,h.measuredL i hi]
  right_measured := by
    intro i hi
    have ne := c.rest (List.mem_append_left _ hi)
    simp [change,ne.1,ne.2,h.measuredR i hi]
  left_ok := h.left
  right_ok := h.right

theorem restrict_match (h : c.Inside z k) (hu : a.insideSectors = z.angles c.U.tail)
    (hv : b.insideSectors = z.angles c.V.tail) (au : a.block = c.U.darts)
    (bv : b.block = c.V.darts) :
    (restrict h hu hv).MatchesAt c.right.start a ∧ (restrict h hu hv).MatchesAt c.left.start b := by
  rw [← c.startU,← c.startV]
  refine ⟨⟨c.U.darts,⟨rfl,c.U.before,c.U.after,c.U.split.mem_iff.mpr (by simp),c.U.block⟩,
    au,?_,?_⟩,⟨c.V.darts,⟨rfl,c.V.before,c.V.after,c.V.split.mem_iff.mpr (by simp),c.V.block⟩,
    bv,?_,?_⟩⟩
  · rw [hu]
    change z.angles c.U.tail = (restrict h hu hv).angles c.U.tail
    exact List.map_congr_left fun i hi => congrArg Int.toNat ((c.tails z a b).1 i hi).symm
  · simp [restrict,change]
  · rw [hv]
    change z.angles c.V.tail = (restrict h hu hv).angles c.V.tail
    exact List.map_congr_left fun i hi => congrArg Int.toNat ((c.tails z a b).2 i hi).symm
  · simp [restrict,change,c.different.symm]

end ConvexOrthogonal.Parallel.Branch
