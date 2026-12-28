import ConvexOrthogonal.SeriesParallel.SeriesBranch

/-! §4.2, le:24, reverse direction for a given series decomposition of the
incidences. In particular no assignment, admissibility or finite cost for
either child is presupposed. Each child inherits the full original bend
function and sector labels, with the physical angle at w recomputed.
The separate task of obtaining the decomposition from the SPQR skeleton
is outside this module. -/

namespace ConvexOrthogonal.Series
open PartialShape PortRecord Join
variable {E : Type} {G H K : Plane E}
  {u w w' v : PoleSpec (Dart E)} {s : State u v}

/-- Topology of a series join before any angle assignment is chosen.
The exposed middle vertex in each child is w. -/
structure Cut (G H : Plane E) where
  A : Branch G
  B : Branch H
  left : A.d = A.left.start
  right : B.d = B.right.start
  distinctU : A.right.start ∉ A.darts
  distinctV : B.left.start ∉ B.darts

namespace Cut

def graph (c : Cut G H) : Plane E where
  edges := G.edges ++ H.edges
  vertices := (c.A.darts ++ c.B.darts) :: (c.A.others ++ c.B.others)
  outer := (c.A.right.linked c.B.right).darts ++ (c.B.left.linked c.A.left).darts
  inner := G.inner ++ H.inner

def Covers (c : Cut G H) (w w' : PoleSpec (Dart E)) : Prop :=
  c.A.darts.Perm w.inside ∧ c.B.darts.Perm w.outside ∧
  c.B.darts.Perm w'.inside ∧ c.A.darts.Perm w'.outside

variable {c : Cut G H} {z : PartialShape c.graph}

/-- The two visits at which the outer walk is cut. -/
structure Sides (c : Cut G H) (z : PartialShape c.graph) : Prop where
  left : z.left = c.B.left.linked c.A.left
  right : z.right = c.A.right.linked c.B.right

theorem Sides.insideA (h : c.Sides z) : c.A.Inside z := by
  refine ⟨List.subset_append_left _ _, ?_, List.subset_append_left _ _, ?_, ?_⟩
  · exact fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  · rw [h.left, Side.linked_darts]; exact List.infix_append_right
  · rw [h.right, Side.linked_darts]; exact List.infix_append_left

theorem Sides.insideB (h : c.Sides z) : c.B.Inside z := by
  refine ⟨List.subset_append_right _ _, ?_, List.subset_append_right _ _, ?_, ?_⟩
  · exact fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  · rw [h.left, Side.linked_darts]; exact List.infix_append_left
  · rw [h.right, Side.linked_darts]; exact List.infix_append_right

theorem Sides.angles (h : c.Sides z) :
    z.angle c.A.d = sectorSize (z.shape.sector c.A.d) ∧
    z.angle c.B.d = sectorSize (z.shape.sector c.B.d) := by
  refine ⟨z.left_measured _ ?_, z.right_measured _ ?_⟩
  · simp [h.left,Side.linked,Side.darts,c.left]
  · simp [h.right,Side.linked,Side.darts,c.right]

private theorem record {z : PartialShape K} (A : Branch G) (B : Branch H)
    (pa : A.darts.Perm w.inside) (pb : B.darts.Perm w.outside)
    (h : PoleOrder K A.d (A.darts ++ B.darts)) :
    ∃ a : PortRecord w, a.block = A.darts ∧ a.rest = B.darts ∧
      a.insideSectors = z.angles A.tail ∧
      a.sectors = (z.angles A.tail ++ [(z.angle B.d).toNat]) ++
        (z.angles B.tail ++ [(z.angle A.d).toNat]) := by
  let sectors := (z.angles A.tail ++ [(z.angle B.d).toNat]) ++
        (z.angles B.tail ++ [(z.angle A.d).toNat])
  have hs : sectors.sum = 4 := by
    have := h.sum z
    simp only [sectors,Branch.darts,angles,List.map_append,List.map_cons,List.sum_append,
      List.sum_nil,List.sum_cons] at this ⊢
    omega
  have pos (x : Dart E) (hx : x ∈ A.darts ++ B.darts) : 0 < (z.angle x).toNat := by
    have := h.positive z x hx
    omega
  have hp (n) (hn : n ∈ sectors) : 0 < n := by
    simp only [sectors,angles,List.mem_append,List.mem_singleton,List.mem_map] at hn
    rcases hn with (⟨x,hx,rfl⟩ | rfl) | (⟨x,hx,rfl⟩ | rfl)
    · exact pos x (by simp [Branch.darts,hx])
    · exact pos B.d (by simp [Branch.darts])
    · exact pos x (by simp [Branch.darts,hx])
    · exact pos A.d (by simp [Branch.darts])
  let a : PortRecord w := {
    block := A.darts, rest := B.darts, sectors := sectors
    block_perm := pa, rest_perm := pb
    sizes := by simp [sectors,angles,Branch.darts]; omega
    positive := hp, total := hs }
  refine ⟨a,rfl,rfl,?_,rfl⟩
  change sectors.take (A.darts.length - 1) = z.angles A.tail
  unfold sectors
  rw [List.append_assoc]
  exact List.take_left' (by simp [Branch.darts,angles])

/-- Read the two compatible full records by cyclically shifting the
actual angle sequence at w. -/
theorem Sides.records (h : c.Sides z) (cov : c.Covers w w') :
    ∃ (a : PortRecord w) (b : PortRecord w'),
      a.block = c.A.darts ∧ b.block = c.B.darts ∧
      a.insideSectors = z.angles c.A.tail ∧ b.insideSectors = z.angles c.B.tail ∧
      a.Junction b (z.shape.sector c.A.d) (z.shape.sector c.B.d) := by
  have mem : c.A.darts ++ c.B.darts ∈ c.graph.vertices := by simp [graph]
  have oa : PoleOrder c.graph c.A.d (c.A.darts ++ c.B.darts) :=
    ⟨rfl, [], _, by simpa using mem, List.append_nil _⟩
  have ob : PoleOrder c.graph c.B.d (c.B.darts ++ c.A.darts) :=
    ⟨rfl, c.A.darts, c.B.darts, mem, rfl⟩
  obtain ⟨a,ba,ra,ia,sa⟩ := record (z:=z) c.A c.B cov.1 cov.2.1 oa
  obtain ⟨b,bb,rb,ib,sb⟩ := record (z:=z) c.B c.A cov.2.2.1 cov.2.2.2 ob
  refine ⟨a,b,ba,bb,ia,ib,ra.trans bb.symm,rb.trans ba.symm,?_,?_⟩
  · rw [sa,ia,ib,h.angles.1,h.angles.2]; rfl
  · rw [sb,ia,ib,h.angles.1,h.angles.2]; rfl

private theorem realize {p : PartialShape G} {a : PortRecord u} {b : PortRecord v}
    (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b) :
    ∃ t : State u v, p.HasState t ∧ t.portU = a ∧ t.portV = b := by
  let t : State u v := {
    portU := a, portV := b, kind := p.kind
    L := summary p.L, R := summary p.R
    realL := ⟨p.L,p.left_ok,rfl⟩, realR := ⟨p.R,p.right_ok,rfl⟩
    balance := by rw [hu.spec.2.2,hv.spec.2.2]; exact p.balance }
  exact ⟨t,⟨rfl,rfl,rfl,hu,hv⟩,rfl,rfl⟩

private theorem start (A : Branch G) :
    A.left.start.1 ∈ G.edges ∧ A.right.start.1 ∈ G.edges := by
  have he (d : Dart E) (hd : d ∈ G.outer) : d.1 ∈ G.edges :=
    (Plane.mem_darts _ _).mp (A.partition.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,by simp,hd⟩))
  exact ⟨he _ (by simp [A.cut,Side.darts]),he _ (by simp [A.cut,Side.darts])⟩

/-- Reverse implication of le:24. All four side words, the original
angle at every retained dart except the two cuts, and the entire bend
assignment come from the parent. -/
theorem backward (h : c.Sides z) (cov : c.Covers w w') (hs : z.HasState s) :
    ∃ (p : PartialShape G) (q : PartialShape H) (x : State u w) (y : State w' v),
      p.HasState x ∧ q.HasState y ∧ Accepted x y s ∧
      c.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      p.shape = z.shape ∧ q.shape = z.shape ∧
      p.left = c.A.left ∧ p.right = c.A.right ∧ q.left = c.B.left ∧ q.right = c.B.right ∧
      (∀ d, d ≠ c.A.d → p.angle d = z.angle d) ∧
      (∀ d, d ≠ c.B.d → q.angle d = z.angle d) ∧
      p.right.start ∉ x.portV.block ∧ q.left.start ∉ y.portU.block := by
  classical
  obtain ⟨a,b,ba,bb,ia,ib,hj⟩ := h.records cov
  let p := Branch.restrict h.insideA ia
  let q := Branch.restrict h.insideB ib
  have pa : p.MatchesAt p.left.start a :=
    c.left ▸ Branch.restrict_match h.insideA ia ba
  have qb : q.MatchesAt q.right.start b :=
    c.right ▸ Branch.restrict_match h.insideB ib bb
  have hu : z.MatchesAt c.A.right.start s.portU := by
    have := hs.2.2.2.1
    rw [h.right] at this
    exact this
  have hv : z.MatchesAt c.B.left.start s.portV := by
    have := hs.2.2.2.2
    rw [h.left] at this
    exact this
  have pu : p.MatchesAt p.right.start s.portU :=
    Branch.restrict_other h.insideA ia c.distinctU (start c.A).2 hu
  have qv : q.MatchesAt q.left.start s.portV :=
    Branch.restrict_other h.insideB ib c.distinctV (start c.B).1 hv
  obtain ⟨x,hx,xu,xw⟩ := realize pu pa
  obtain ⟨y,hy,yw,yv⟩ := realize qb qv
  refine ⟨p,q,x,y,hx,hy,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · have hl : z.L = path q.L (z.shape.sector c.A.d) p.L := by
      rw [L,h.left,Side.linked_word,c.left]
      rfl
    have hr : z.R = path p.R (z.shape.sector c.B.d) q.R := by
      rw [R,h.right,Side.linked_word,c.right]
      rfl
    apply (accepted_iff hx hy).mpr
    refine ⟨z.shape.sector c.A.d,z.shape.sector c.B.d,?_,rfl,hs.1,xu,yv,?_,?_,?_,?_⟩
    · rw [xw,yw]; exact hj
    · rw [← hl]; exact z.left_ok
    · rw [← hr]; exact z.right_ok
    · rw [← hl]; exact hs.2.1
    · rw [← hr]; exact hs.2.2.1
  · change c.graph.cost z.shape = G.cost z.shape + H.cost z.shape
    simp [graph,Plane.cost]
  · exact fun d hd => by simp [p,Branch.restrict,Branch.change,hd]
  · exact fun d hd => by simp [q,Branch.restrict,Branch.change,hd]
  · rw [xw,ba]; exact c.distinctU
  · rw [yw,bb]; exact c.distinctV

end Cut
end ConvexOrthogonal.Series

