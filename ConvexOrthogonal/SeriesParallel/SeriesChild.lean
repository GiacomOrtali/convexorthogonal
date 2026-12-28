import ConvexOrthogonal.SeriesParallel.SeriesJunction
import ConvexOrthogonal.SeriesParallel.Routes
import ConvexOrthogonal.SeriesParallel.Joins

/-! §4.2, le:24. Isolate a vertex to be identified in a series join.
A child can be copied into a larger assignment with a change at just the
starting dart of one side. This preserves both side words, every inner
face, and each other vertex. The new sum on the affected block is exact. -/
namespace ConvexOrthogonal
namespace Side
variable {E : Type}

def linked (a b : Side E) : Side E := ⟨a.start, a.rest ++ b.darts⟩

@[simp] theorem linked_darts (a b : Side E) : (a.linked b).darts = a.darts ++ b.darts := rfl

theorem linked_word (a b : Side E) (s : Shape E) :
    (a.linked b).word s = Join.path (a.word s) (s.sector b.start) (b.word s) := by
  change _ ++ s.boundary (a.rest ++ b.darts) = _
  rw [Shape.boundary_append]
  have hb : s.boundary b.darts = s.chunk b.start ++ s.boundary b.rest := rfl
  simp only [hb, Shape.chunk, Join.path, word, List.append_assoc]
  rfl

theorem linked_measured {a b : Side E} {s : Shape E} {f : Dart E → Int}
    (ha : a.measured s f) (hb : b.measured s f) (hs : f b.start = sectorSize (s.sector b.start)) :
    (a.linked b).measured s f := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact ha d h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs
  · exact hb d h

end Side

namespace Series
open PartialShape
variable {E : Type} {G H : Plane E} {p : PartialShape G} {d : Dart E} {u : PoleSpec (Dart E)}
  {a : PortRecord u} {z : Shape E} {f : Dart E → Int} {t : Option Letter}

/-- The vertex in G can start anywhere in its cyclic order. The record
starts specifically at the dart exposed by cutting the outer walk. -/
structure Piece (p : PartialShape G) (d : Dart E) (a : PortRecord u) where
  before : List (Dart E)
  after : List (Dart E)
  others : List (List (Dart E))
  split : G.vertices.Perm ((before ++ after) :: others)
  block : after ++ before = a.block
  matchesAt : p.MatchesAt d a
  position : d = p.left.start ∨ d = p.right.start

theorem piece_exists (hm : p.MatchesAt d a) (hp : d = p.left.start ∨ d = p.right.start) :
    Nonempty (Piece p d a) := by
  obtain ⟨_, x, y, hv, hblock⟩ := hm.spec.1
  obtain ⟨m, n, h⟩ := List.mem_iff_append.mp hv
  exact ⟨x, y, m ++ n, by rw [h]; exact List.perm_middle, hblock, hm, hp⟩

theorem Piece.vertices (c : Piece p d a) : (a.block ++ c.others.flatten).Perm (Plane.darts G.edges) := by
  have h := c.split.symm.flatten.trans p.partition.vertices
  rw [List.flatten_cons] at h
  rw [← c.block]
  exact (List.perm_append_comm.append_right _).trans h

theorem Piece.euler (c : Piece p d a) : c.others.length + G.inner.length = G.edges.length := by
  have h := c.split.length_eq
  rw [List.length_cons] at h
  have := p.euler
  omega

theorem Piece.mem (c : Piece p d a) : d ∈ a.block := by
  obtain ⟨xs, hx⟩ := List.head?_eq_some_iff.mp c.matchesAt.spec.1.1
  simp [hx]

theorem Piece.other (c : Piece p d a) {v : List (Dart E)} (hv : v ∈ c.others)
    {x : Dart E} (hx : x ∈ v) : x.1 ∈ G.edges ∧ x ≠ d := by
  have hm := List.mem_flatten.mpr ⟨v,hv,hx⟩
  have hn := c.vertices.symm.nodup (Plane.darts_nodup _ p.partition.unique)
  exact ⟨(Plane.mem_darts _ _).mp (c.vertices.mem_iff.mp (List.mem_append_right _ hm)),
    ((List.nodup_append.mp hn).2.2 d c.mem x hm).symm⟩

theorem Piece.walks (_c : Piece p d a) :
    (p.right.start :: p.left.start :: (p.right.rest ++ (p.left.rest ++ G.inner.flatten))).Perm
      (Plane.darts G.edges) := by
  have h := p.partition.walks
  simp only [List.flatten_cons, p.cut, Side.darts, List.cons_append, List.append_assoc] at h
  exact ((List.perm_middle.symm).cons _).trans h

theorem Piece.interior (c : Piece p d a) {x : Dart E}
    (hx : x ∈ p.right.rest ++ (p.left.rest ++ G.inner.flatten)) : x.1 ∈ G.edges ∧ x ≠ d := by
  have hn := c.walks.symm.nodup (Plane.darts_nodup _ p.partition.unique)
  rw [List.nodup_cons, List.nodup_cons] at hn
  refine ⟨(Plane.mem_darts _ _).mp (c.walks.mem_iff.mp
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))), ?_⟩
  intro h
  rcases c.position with hl | hr
  · exact hn.2.1 (h.trans hl ▸ hx)
  · exact hn.1 (List.mem_cons_of_mem _ (h.trans hr ▸ hx))

/-- The assignments are total functions. Only their restrictions to the
child's edge list are constrained here. -/
structure Copy (p : PartialShape G) (d : Dart E)
    (z : Shape E) (f : Dart E → Int) (t : Option Letter) : Prop where
  bends : ∀ e ∈ G.edges, z.bends e = p.shape.bends e
  rest : ∀ x : Dart E, x.1 ∈ G.edges → x ≠ d → f x = p.angle x ∧ z.sector x = p.shape.sector x
  angle : f d = sectorSize t
  turn : z.sector d = t

theorem Copy.turns (h : Copy p d z f t) {x : Dart E} (hx : x.1 ∈ G.edges) :
    z.turns x = p.shape.turns x := by rw [Shape.turns, Shape.turns, h.bends x.1 hx]

theorem Copy.sizes (h : Copy p d z f t) (x : Dart E) (hx : x.1 ∈ G.edges) :
    1 ≤ f x ∧ f x ≤ 4 := by
  by_cases he : x = d
  · rw [he,h.angle]; have := sectorSize_bounds t; omega
  · rw [(h.rest _ hx he).1]
    exact p.sizes _ ((Plane.mem_darts _ _).mpr hx)

theorem Copy.block (h : Copy p d z f t) (c : Piece p d a) :
    (a.block.map f).sum = sectorSize t + 4 - (a.alpha : Int) := by
  have hs : (a.block.map p.angle).sum = 4 := by
    have := p.sectors (c.before ++ c.after) (c.split.mem_iff.mpr (by simp))
    rw [← c.block, List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at this
    omega
  have hn := (List.nodup_append.mp a.nodup).1
  obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp c.matchesAt.spec.1.1
  rw [hv, List.map_cons, List.sum_cons] at hs ⊢
  rw [hv, List.nodup_cons] at hn
  have hf : v.map f = v.map p.angle := by
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ a.block := by simp [hv, hx]
    have hed := (Plane.mem_darts _ _).mp (c.vertices.mem_iff.mp (List.mem_append_left _ hx'))
    exact (h.rest x hed (fun e => hn.1 (e ▸ hx))).1
  rw [hf, h.angle, c.matchesAt.spec.2.2]
  omega

theorem Copy.vertex (h : Copy p d z f t) (c : Piece p d a) {v : List (Dart E)}
    (hv : v ∈ c.others) : (v.map f).sum = 4 := by
  have eq : v.map f = v.map p.angle :=
    List.map_congr_left (fun x hx => (h.rest _ (c.other hv hx).1 (c.other hv hx).2).1)
  rw [eq, p.sectors v (c.split.mem_iff.mpr (List.mem_cons_of_mem _ hv))]

theorem Copy.internal (h : Copy p d z f t) (c : Piece p d a) {v : List (Dart E)}
    (hv : v ∈ G.inner) :
    (∀ x ∈ v, f x = sectorSize (z.sector x)) ∧
    rot (z.boundary v) = 4 ∧ CyclicNoPair .F (z.boundary v) := by
  obtain ⟨hm,hr⟩ := p.internal v hv
  have eq (x) (hx : x ∈ v) :
      f x = p.angle x ∧ z.sector x = p.shape.sector x ∧ z.turns x = p.shape.turns x := by
    obtain ⟨he,hd⟩ := c.interior (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨v,hv,hx⟩)))
    exact ⟨(h.rest x he hd).1, (h.rest x he hd).2, h.turns he⟩
  have hb : z.boundary v = p.shape.boundary v := by
    unfold Shape.boundary
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    rw [Shape.chunk, Shape.chunk, (eq x hx).2.1, (eq x hx).2.2]
  rw [hb]
  exact ⟨fun x hx => by rw [(eq x hx).1, (eq x hx).2.1, hm x hx], hr⟩

theorem Copy.side (h : Copy p d z f t) (c : Piece p d a) {v : Side E}
    (hv : v = p.left ∨ v = p.right) :
    v.word z = v.word p.shape ∧ v.measured z f := by
  have rest (x) (hx : x ∈ v.rest) : f x = p.angle x ∧ z.sector x = p.shape.sector x := by
    have hm : x ∈ p.right.rest ++ (p.left.rest ++ G.inner.flatten) := by
      rcases hv with rfl | rfl <;> simp [hx]
    exact h.rest _ (c.interior hm).1 (c.interior hm).2
  have inh : v.Inherited z p.shape := by
    refine ⟨?_,fun x hx => (rest x hx).2⟩
    intro x hx
    apply h.turns
    apply (Plane.mem_darts _ _).mp
    apply p.partition.walks.mem_iff.mp
    refine List.mem_flatten.mpr ⟨G.outer, by simp, ?_⟩
    rw [p.cut]
    rcases hv with rfl | rfl <;> simp [hx]
  have measure : v.measured p.shape p.angle := by
    rcases hv with rfl | rfl
    · exact p.left_measured
    · exact p.right_measured
  exact ⟨inh.word_eq, fun x hx => by rw [(rest x hx).1, (rest x hx).2, measure x hx]⟩

/-- Distinct poles are required here. Without this condition the general
incidence data alone do not ensure that the other record survives. -/
theorem Copy.survives (h : Copy p d z f t) (c : Piece p d a) {x : Dart E}
    (hx : x ∉ a.block) {v : PoleSpec (Dart E)} {b : PortRecord v}
    (hb : p.MatchesAt x b) (parent : PartialShape H) (hf : parent.angle = f)
    (hv : c.others ⊆ H.vertices) : parent.MatchesAt x b := by
  obtain ⟨block, ⟨head,m,n,hm,hb'⟩, he, hi, ho⟩ := hb
  have pos : x ∈ block := by
    obtain ⟨xs,ht⟩ := List.head?_eq_some_iff.mp head
    simp [ht]
  have fromBlock (y) (hy : y ∈ block) : y ∈ m ++ n :=
    List.perm_append_comm.mem_iff.mp (hb' ▸ hy : y ∈ n ++ m)
  have old : m ++ n ∈ c.others := by
    rcases List.mem_cons.mp (c.split.mem_iff.mp hm) with eq | hold
    · apply False.elim
      apply hx
      rw [← c.block]
      exact List.perm_append_comm.mem_iff.mp (eq ▸ fromBlock x pos)
    · exact hold
  have eq (y) (hy : y ∈ block) : parent.angle y = p.angle y := by
    obtain ⟨hed,hne⟩ := c.other old (fromBlock y hy)
    exact hf ▸ (h.rest y hed hne).1
  refine ⟨block, ⟨head,m,n,hv old,hb'⟩, he, ?_, ?_⟩
  · rw [hi]
    exact List.map_congr_left (fun y hy => congrArg Int.toNat (eq y (List.mem_of_mem_drop hy)).symm)
  · rw [ho, eq x pos]

end Series
end ConvexOrthogonal

