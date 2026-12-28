import ConvexOrthogonal.SeriesParallel.SeriesAcceptance

/-! §4.2, le:24, restriction of an arbitrary assignment to one child.
Branch records incidence data only. It fixes no angles, bends, types,
costs or feasible states. The exposed sector is the sum of all the
sectors removed at the series junction. -/

namespace ConvexOrthogonal.Series
open PartialShape
variable {E : Type} {G K : Plane E}

/-- Incidence data for the child, with the shared vertex cut at d. -/
structure Branch (G : Plane E) where
  left : Side E
  right : Side E
  d : Dart E
  tail : List (Dart E)
  before : List (Dart E)
  after : List (Dart E)
  others : List (List (Dart E))
  block : after ++ before = d :: tail
  split : G.vertices.Perm ((before ++ after) :: others)
  position : d = left.start ∨ d = right.start
  cut : G.outer = right.darts ++ left.darts
  partition : G.Partitions
  euler : G.vertices.length + G.inner.length = G.edges.length + 1

namespace Branch
variable {z : PartialShape K} {u w : PoleSpec (Dart E)} {a : PortRecord w} {c : Branch G}

def darts (c : Branch G) := c.d :: c.tail

structure Inside (c : Branch G) (z : PartialShape K) : Prop where
  edges : G.edges ⊆ K.edges
  vertices : c.others ⊆ K.vertices
  inner : G.inner ⊆ K.inner
  left : List.IsInfix c.left.darts z.left.darts
  right : List.IsInfix c.right.darts z.right.darts

theorem vertices (c : Branch G) : (c.darts ++ c.others.flatten).Perm (Plane.darts G.edges) := by
  have h := c.split.symm.flatten.trans c.partition.vertices
  rw [List.flatten_cons] at h
  rw [darts, ← c.block]
  exact (List.perm_append_comm.append_right _).trans h

theorem nodup (c : Branch G) : (c.darts ++ c.others.flatten).Nodup :=
  c.vertices.symm.nodup (Plane.darts_nodup _ c.partition.unique)

theorem tail_fact (c : Branch G) {d : Dart E} (h : d ∈ c.tail) : d.1 ∈ G.edges ∧ d ≠ c.d := by
  have hn := (List.nodup_cons.mp (List.nodup_append.mp c.nodup).1).1
  exact ⟨(Plane.mem_darts _ _).mp (c.vertices.mem_iff.mp
    (List.mem_append_left _ (List.mem_cons_of_mem _ h))), fun e => hn (e ▸ h)⟩

theorem other_fact (c : Branch G) {v : List (Dart E)} (hv : v ∈ c.others)
    {d : Dart E} (hd : d ∈ v) : d ≠ c.d :=
  ((List.nodup_append.mp c.nodup).2.2 c.d (by simp [darts]) d
    (List.mem_flatten.mpr ⟨_,hv,hd⟩)).symm

theorem unchanged (c : Branch G) {d : Dart E}
    (h : d ∈ c.right.rest ++ (c.left.rest ++ G.inner.flatten)) : d ≠ c.d := by
  have hp := c.partition.walks
  simp only [List.flatten_cons,c.cut,Side.darts,List.cons_append,List.append_assoc] at hp
  have hn := (List.Perm.cons _ List.perm_middle).nodup
    (hp.symm.nodup (Plane.darts_nodup _ c.partition.unique))
  rw [List.nodup_cons, List.nodup_cons] at hn
  intro he
  rcases c.position with hl | hr
  · exact hn.2.1 (he.trans hl ▸ h)
  · exact hn.1 (List.mem_cons_of_mem _ (he.trans hr ▸ h))

private theorem side_rest {x y : Side E} (h : List.IsInfix x.darts y.darts) :
    x.rest ⊆ y.rest := by
  obtain ⟨m,n,he⟩ := h
  intro d hd
  cases m with
  | nil =>
    simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he
    simp [← he.2,hd]
  | cons a m =>
    simp only [Side.darts, List.cons_append, List.cons.injEq] at he
    simp [← he.2,hd]

variable [DecidableEq E]

def change (c : Branch G) (z : PartialShape K) (a : PortRecord w) (x : Dart E) : Int :=
  if x = c.d then (a.alpha : Int) else z.angle x

omit [DecidableEq E] in
private theorem sum_angles {xs : List (Dart E)} (h : ∀ x ∈ xs, 1 ≤ z.angle x) :
    (xs.map z.angle).sum = ((z.angles xs).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [angles,List.map_cons,List.sum_cons,Int.natCast_add] at *
    omega

theorem Inside.sectors (h : c.Inside z) (hi : a.insideSectors = z.angles c.tail)
    (v) (hv : v ∈ G.vertices) : (v.map (c.change z a)).sum = 4 := by
  rcases List.mem_cons.mp (c.split.mem_iff.mp hv) with rfl | hv'
  · have eq : c.tail.map (c.change z a) = c.tail.map z.angle :=
      List.map_congr_left (fun x hx => by simp [change,(c.tail_fact hx).2])
    have hs : (c.darts.map (c.change z a)).sum = 4 := by
      have pos (x) (hx : x ∈ c.tail) :=
        (z.sizes x ((Plane.mem_darts _ _).mpr (h.edges (c.tail_fact hx).1))).1
      have := a.inside_add_alpha
      rw [darts,List.map_cons,List.sum_cons,eq,sum_angles pos,← hi]
      simp only [change,↓reduceIte]
      omega
    rw [darts,← c.block,List.map_append,List.sum_append] at hs
    rw [List.map_append,List.sum_append]
    omega
  · have eq : v.map (c.change z a) = v.map z.angle :=
      List.map_congr_left (fun x hx => by simp [change,c.other_fact hv' hx])
    rw [eq,z.sectors _ (h.vertices hv')]

/-- Every inner face is copied literally. Only one physical angle changes,
and that angle is skipped by both new linear boundary words. -/
def restrict (h : c.Inside z) (hi : a.insideSectors = z.angles c.tail) : PartialShape G where
  shape := z.shape
  angle := c.change z a
  left := c.left
  right := c.right
  kind := z.kind
  partition := c.partition
  euler := c.euler
  sectors := h.sectors hi
  sizes := by
    intro x hx
    by_cases he : x = c.d
    · simp only [change, he, ↓reduceIte]
      have := a.degree_lower
      have := a.alpha_le_four
      omega
    · rw [change, ite_eq_right he]
      exact z.sizes x ((Plane.mem_darts _ _).mpr (h.edges ((Plane.mem_darts _ _).mp hx)))
  internal := by
    intro v hv
    obtain ⟨hm,hv'⟩ := z.internal v (h.inner hv)
    refine ⟨fun x hx => ?_,hv'⟩
    have ne := c.unchanged (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨v,hv,hx⟩)))
    rw [change, ite_eq_right ne, hm x hx]
  cut := c.cut
  left_measured := by
    intro x hx
    have he := c.unchanged (List.mem_append_right _ (List.mem_append_left _ hx))
    rw [change,ite_eq_right he,z.left_measured x (side_rest h.left hx)]
  right_measured := by
    intro x hx
    have he := c.unchanged (List.mem_append_left _ hx)
    rw [change,ite_eq_right he,z.right_measured x (side_rest h.right hx)]
  left_ok := z.left_ok.infix_of (Side.in_side h.left)
  right_ok := z.right_ok.infix_of (Side.in_side h.right)

theorem restrict_match (h : c.Inside z) (hi : a.insideSectors = z.angles c.tail)
    (ha : a.block = c.darts) : (restrict h hi).MatchesAt c.d a := by
  refine ⟨c.darts, ⟨rfl,c.before,c.after,c.split.mem_iff.mpr (by simp),c.block⟩,ha,?_,?_⟩
  · rw [hi]
    change z.angles c.tail = (restrict h hi).angles c.tail
    exact List.map_congr_left (fun x hx => by simp [restrict,change,(c.tail_fact hx).2])
  · simp [restrict,change]

omit [DecidableEq E] in
private theorem unique_vertex {xs : List (List (Dart E))} {v t : List (Dart E)} {x : Dart E}
    (hn : xs.flatten.Nodup) (hv : v ∈ xs) (ht : t ∈ xs) (hx : x ∈ v) (hy : x ∈ t) : v = t := by
  obtain ⟨m,n,rfl⟩ := List.mem_iff_append.mp hv
  have hp := (List.perm_middle.flatten).nodup hn
  rw [List.flatten_cons,List.nodup_append] at hp
  rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp ht) with he | ho
  · exact he.symm
  exact False.elim (hp.2.2 x hx x (List.mem_flatten.mpr ⟨_,ho,hy⟩) rfl)

/-- The inherited pole record is retained, including all of its outside
subdivisions. The proof uses uniqueness of a vertex containing a dart. -/
theorem restrict_other (h : c.Inside z) (hi : a.insideSectors = z.angles c.tail)
    {x : Dart E} (hx : x ∉ c.darts) (he : x.1 ∈ G.edges)
    {r : PortRecord u} (hr : z.MatchesAt x r) : (restrict h hi).MatchesAt x r := by
  obtain ⟨b, ⟨head,m,n,hm,hb⟩, hblock, hin, hout⟩ := hr
  have pos : x ∈ b := List.mem_of_mem_head? head
  have fromBlock (y) (hy : y ∈ b) : y ∈ m ++ n :=
    List.perm_append_comm.mem_iff.mp (hb ▸ hy : y ∈ n ++ m)
  have old : m ++ n ∈ c.others := by
    have ht := c.vertices.mem_iff.mpr ((Plane.mem_darts x _).mpr he)
    obtain ⟨t,ht,hxt⟩ := List.mem_flatten.mp ((List.mem_append.mp ht).resolve_left hx)
    have hn := z.partition.vertices.symm.nodup (Plane.darts_nodup _ z.partition.unique)
    rw [unique_vertex hn hm (h.vertices ht) (fromBlock x pos) hxt]
    exact ht
  have eq (y) (hy : y ∈ b) : (restrict h hi).angle y = z.angle y := by
    simp [restrict,change,c.other_fact old (fromBlock y hy)]
  refine ⟨b, ⟨head,m,n,c.split.mem_iff.mpr (List.mem_cons_of_mem _ old),hb⟩,hblock,?_,?_⟩
  · rw [hin]
    exact List.map_congr_left (fun y hy => congrArg Int.toNat (eq y (List.mem_of_mem_drop hy)).symm)
  · rw [hout,eq x pos]

end Branch
end ConvexOrthogonal.Series

