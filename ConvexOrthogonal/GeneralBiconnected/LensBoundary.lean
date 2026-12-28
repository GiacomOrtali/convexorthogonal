import ConvexOrthogonal.GeneralBiconnected.LensMoves
import ConvexOrthogonal.SeriesParallel.ParallelFaces

/-! §5.2, le:intrinsic-lens. Local incidences at a cut of the two outer paths. -/

namespace ConvexOrthogonal.Lens
variable {E : Type} {G : Plane E} {p : PartialShape G}

/-- A connected path has no internal faces and every vertex has degree
at most two. We allow either obstruction to this description. -/
def NonChain (G : Plane E) : Prop :=
  G.inner ≠ [] ∨ ∃ l ∈ G.vertices, 3 ≤ l.length

namespace Boundary
variable {x y d : Dart E} {a b : List (Dart E)}

theorem unique (hp : G.Partitions) (ha : a ∈ G.vertices) (hb : b ∈ G.vertices)
    (hx : x ∈ a) (hy : x ∈ b) : a = b := by
  obtain ⟨m,n,hm⟩ := List.mem_iff_append.mp ha
  have hn := hp.vertices.symm.nodup (Plane.darts_nodup _ hp.unique)
  rw [hm] at hn hb
  have ht := List.perm_middle.flatten.nodup hn
  rw [List.flatten_cons,List.nodup_append] at ht
  rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hb) with he | ho
  · exact he.symm
  exact False.elim (ht.2.2 x hx x (List.mem_flatten.mpr ⟨_,ho,hy⟩) rfl)

theorem nodup (hp : G.Partitions) (ha : a ∈ G.vertices) : a.Nodup := by
  obtain ⟨m,n,hm⟩ := List.mem_iff_append.mp ha
  have hn := hp.vertices.symm.nodup (Plane.darts_nodup _ hp.unique)
  rw [hm] at hn
  have ht := List.perm_middle.flatten.nodup hn
  rw [List.flatten_cons] at ht
  exact (List.nodup_append.mp ht).1

theorem next_mem (h : CyclicNext a x y) : x ∈ a ∧ y ∈ a := by
  constructor
  · obtain ⟨m,n,rfl,_⟩ := h; simp
  · obtain ⟨m,n,e,_⟩ := h.reverse
    rw [← List.mem_reverse,e]; simp

theorem self_next (hn : a.Nodup) (h : CyclicNext a x x) : a = [x] := by
  obtain ⟨m,n,rfl,he⟩ := h
  have hm : x ∉ m := fun hx => (List.nodup_append.mp hn).2.2 x hx x (by simp) rfl
  have hn' := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  cases n with
  | cons y ys =>
    have : y = x := Option.some.inj he
    exact False.elim (hn' (by simp [this]))
  | nil =>
    cases m with
    | nil => rfl
    | cons y ys =>
      have : y = x := Option.some.inj he
      exact False.elim (hm (by simp [this]))

def Bad (G : Plane E) (x : Dart E) : Prop :=
  x.twin ∉ G.outer ∨
    ∃ l ∈ G.vertices, x ∈ l ∧ (3 ≤ l.length ∨ ∃ y ∈ l, y ∉ G.outer)

theorem not_bad (hp : G.Partitions) (ha : a ∈ G.vertices) (hx : x ∈ a)
    (hs : a ⊆ G.outer) (hl : a.length ≤ 2) (ht : x.twin ∈ G.outer) : ¬Bad G x := by
  rintro (h|⟨b,hb,hx',h⟩)
  · exact h ht
  obtain rfl := unique hp ha hb hx hx'
  rcases h with h | ⟨y,hy,h⟩
  · omega
  · exact h (hs hy)

private theorem pos_sum (p : PartialShape G) (xs : List (Dart E))
    (h : ∀ x ∈ xs, 1 ≤ p.angle x) : (xs.length : Int) ≤ (xs.map p.angle).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have := h i (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add]
    omega

/-- At the next vertex the two boundary sectors either leave a positive
angle for another incidence, or the vertex consists of exactly these darts. -/
theorem room_or_pair (p : PartialShape G) (ha : a ∈ G.vertices)
    (hx : x ∈ a) (hy : y ∈ a) (ne : x ≠ y) :
    p.angle x + p.angle y < 4 ∨
      (p.angle x + p.angle y = 4 ∧ a.Perm [x,y]) := by
  obtain ⟨m,n,hm⟩ := List.mem_iff_append.mp hx
  have h' : y ∈ x :: (m ++ n) := List.perm_middle.mem_iff.mp (hm ▸ hy)
  obtain ⟨i,j,hij⟩ := List.mem_iff_append.mp ((List.mem_cons.mp h').resolve_left ne.symm)
  have he : a.Perm (x :: y :: (i ++ j)) := by
    rw [hm]
    exact List.perm_middle.trans (.cons _ (by rw [hij]; exact List.perm_middle))
  have hs := p.sectors _ ha
  have hp (x) (hx : x ∈ i ++ j) : 1 ≤ p.angle x := by
    apply (p.sizes _ _).1
    exact p.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨a,ha,he.mem_iff.mpr (by simp [hx])⟩)
  have lb := pos_sum p _ hp
  have sum : ((x :: y :: (i ++ j)).map p.angle).sum = 4 := by
    rw [hm,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hs
    have hj := congrArg (fun l => (l.map p.angle).sum) hij
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hj ⊢
    omega
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at sum
  by_cases h : i ++ j = []
  · rw [h] at he sum
    simp at sum
    exact .inr ⟨sum,he⟩
  · have := List.length_pos_iff.mpr h
    exact .inl (by omega)

end Boundary
end ConvexOrthogonal.Lens

