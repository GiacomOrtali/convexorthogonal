import ConvexOrthogonal.SeriesParallel.Restriction

/-! §4.1 `le:22`. Consecutive darts of a restricted path remain on one
face when their local successor at the intermediate vertex is unchanged.
The endpoint vertices impose no condition. -/

namespace ConvexOrthogonal
namespace Route
variable {α : Type} {x y z : α} {l a b : List α}

theorem split_unique {a b c d : List α} (h : (a ++ x :: b).Nodup)
    (e : a ++ x :: b = c ++ x :: d) : a = c ∧ b = d := by
  have hc : (c ++ x :: d).Nodup := e ▸ h
  have na : x ∉ a := fun hm => (List.nodup_append.mp h).2.2 x hm x (by simp) rfl
  have nc : x ∉ c := fun hm => (List.nodup_append.mp hc).2.2 x hm x (by simp) rfl
  rcases List.append_eq_append_iff.mp e with ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩
  · cases k with
    | nil => simp_all
    | cons u k =>
      have := (List.cons.inj hs).1
      exact (nc (by simp [hk, this])).elim
  · cases k with
    | nil => simp_all
    | cons u k =>
      have := (List.cons.inj hs).1
      exact (na (by simp [hk, this])).elim

theorem next_unique (h : l.Nodup) (p : CyclicNext l x y) (q : CyclicNext l x z) : y = z := by
  obtain ⟨a,b,rfl,hb⟩ := p
  obtain ⟨c,d,e,hd⟩ := q
  obtain ⟨rfl,rfl⟩ := split_unique h e
  exact Option.some.inj (hb.symm.trans hd)

theorem next_exists (hx : x ∈ l) : ∃ y ∈ l, CyclicNext l x y := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨y,hy⟩ : ∃ y, (b ++ a ++ [x]).head? = some y := by
    exact ⟨_, List.head?_eq_some_head (by simp)⟩
  have hm : y ∈ b ++ a ++ [x] := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hy
    simp [ht]
  simp only [List.mem_append, List.mem_singleton] at hm
  exact ⟨y, by rcases hm with (h|h)|h <;> simp [h], a, b, rfl, hy⟩

private theorem unique_block {ls : List (List α)} (hn : ls.flatten.Nodup)
    (ha : a ∈ ls) (hb : b ∈ ls) (hx : x ∈ a) (hy : x ∈ b) : a = b := by
  induction ls with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn.2.2 x hx x (List.mem_flatten.mpr ⟨b,hb',hy⟩) rfl).elim
    · exact (hn.2.2 x hy x (List.mem_flatten.mpr ⟨a,ha',hx⟩) rfl).elim
    · exact ih hn.2.1 ha' hb'

theorem across_blocks {ls : List (List α)} (hn : ls.flatten.Nodup)
    (ha : a ∈ ls) (hb : b ∈ ls) (hp : CyclicNext a x y) (hq : CyclicNext b x z) :
    y = z := by
  have hx : x ∈ a := by obtain ⟨i,j,rfl,_⟩ := hp; simp
  have hy : x ∈ b := by obtain ⟨i,j,rfl,_⟩ := hq; simp
  obtain rfl := unique_block hn ha hb hx hy
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  rw [List.flatten_append, List.flatten_cons] at hn
  exact next_unique (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1 hp hq

/-- Only internal transitions in a segment are tested. -/
def Along (P : α → α → Prop) (xs : List α) := ∀ x y, List.IsInfix [x,y] xs → P x y

theorem along_rotate (a b : List α) : Along (CyclicNext (a ++ b)) (b ++ a) := by
  rintro x y ⟨i,j,hij⟩
  rw [List.append_assoc] at hij
  rcases List.append_eq_append_iff.mp hij with ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩
  · cases k with
    | nil =>
      simp only [List.nil_append] at hs
      exact ⟨[], y :: j ++ b, by simp [← hs], rfl⟩
    | cons z k =>
      have he := List.cons.inj hs
      have hx : x = z := he.1
      have hy : y :: j = k ++ a := he.2
      refine ⟨a ++ i, k, by simp [hk, hx], ?_⟩
      rw [← List.append_assoc k a i, ← hy]
      rfl
  · exact ⟨k, y :: (j ++ b), by simp [hs], rfl⟩

variable {P : α → α → Prop}

theorem Along.tail {x : α} (h : Along P (x :: l)) : Along P l :=
  fun i j he => h i j (List.infix_cons he)

theorem Along.first (h : Along P (x :: y :: l)) : P x y :=
  h x y ⟨[], l, rfl⟩

private theorem contained (hfun : ∀ {i j k}, P i j → P i k → j = k)
    (hclosed : ∀ i ∈ l, ∃ j ∈ l, P i j)
    (hx : x ∈ l) (h : Along P (x :: a)) : x :: a ⊆ l := by
  induction a generalizing x with
  | nil => simpa
  | cons y ys ih =>
    obtain ⟨j,hj,hij⟩ := hclosed x hx
    have hy : y ∈ l := (hfun h.first hij).symm ▸ hj
    exact List.cons_subset.mpr ⟨hx, ih hy h.tail⟩

private theorem matchPrefix (hfun : ∀ {i j k}, P i j → P i k → j = k)
    (h : Along P (x :: a)) (g : Along P (x :: b)) (e : a.length ≤ b.length) :
    List.IsPrefix (x :: a) (x :: b) := by
  induction a generalizing x b with
  | nil => exact ⟨b,rfl⟩
  | cons y ys ih =>
    cases b with
    | nil => simp at e
    | cons z zs =>
      obtain rfl := hfun h.first g.first
      obtain ⟨t,ht⟩ := ih h.tail g.tail (by simpa using e)
      exact ⟨t, by rw [List.cons_append, ht]⟩

theorem cyclic_factor (hfun : ∀ {i j k}, P i j → P i k → j = k)
    (hf : ∀ i j, CyclicNext l i j → P i j) (hx : x ∈ l)
    (h : Along P (x :: a)) (hn : (x :: a).Nodup) : CyclicFactor (x :: a) l := by
  have hclosed (i) (hi : i ∈ l) : ∃ j ∈ l, P i j := by
    obtain ⟨j,hj,he⟩ := next_exists hi
    exact ⟨j,hj,hf _ _ he⟩
  have hlen := hn.length_le_of_subset (contained (P:=P) hfun hclosed hx h)
  obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨b,x::c,rfl,?_⟩
  have hg : Along P ((x :: c) ++ b) :=
    fun i j he => hf i j (along_rotate b (x :: c) i j he)
  apply List.IsPrefix.isInfix
  apply matchPrefix (P:=P) hfun h hg
  simp at hlen ⊢
  omega

end Route
namespace Plane
variable {E : Type} {G : Plane E}

def Successor (G : Plane E) (x y : Dart E) : Prop :=
  ∃ v ∈ G.vertices, CyclicNext v x.twin y

theorem darts_nodup (es : List E) (h : es.Nodup) : (darts es).Nodup := by
  induction es with
  | nil => simp [darts]
  | cons e es ih =>
    obtain ⟨he, hu⟩ := List.nodup_cons.mp h
    change ((e,false) :: (e,true) :: darts es).Nodup
    simp [List.nodup_cons, mem_darts, he, ih hu]

theorem Partitions.successor_unique (h : G.Partitions) {x y z : Dart E}
    (hy : G.Successor x y) (hz : G.Successor x z) : y = z := by
  obtain ⟨v,hv,he⟩ := hy
  obtain ⟨w,hw,hf⟩ := hz
  have hn := h.vertices.symm.nodup (darts_nodup G.edges h.unique)
  exact Route.across_blocks hn hv hw he hf

/-- Only the first dart must be placed on the face. The local successor
rule is enough to place the entire path, with no switch to a different face. -/
theorem follows_face (h : G.Partitions) (hf : G.FollowsRotation)
    {l : List (Dart E)} (hl : l ∈ G.outer :: G.inner) {p : Side E}
    (hx : p.start ∈ l) (hn : p.darts.Nodup) (hs : Route.Along G.Successor p.darts) :
    CyclicFactor p.darts l :=
  Route.cyclic_factor (P := G.Successor) h.successor_unique (hf l hl) hx hs hn

/-- `le:22` for a path traced in a complete face, including a face
whose linearization cuts through the path. -/
theorem restrict_face {s z : Shape E} (h : G.Partitions) (hf : G.FollowsRotation)
    (hc : G.Convex s) {t : PathType} {l : List (Dart E)} (hl : (t,l) ∈ G.faces)
    {p : Side E} (hx : p.start ∈ l) (hn : p.darts.Nodup)
    (hs : Route.Along G.Successor p.darts) (hi : p.Inherited z s) :
    CyclicFactor (p.word z) (s.boundary l) ∧ Admissible t (p.word z) ∧
    caps (p.word z) ≤ cyclicCaps (s.boundary l) := by
  have hm : l ∈ G.outer :: G.inner := by
    simp [faces] at hl
    rcases hl with ⟨_,rfl⟩ | ⟨l',hl',_,rfl⟩ <;> simp_all
  exact Side.inherit_cyclic (follows_face h hf hm hx hn hs) hi (hc.2 _ hl).2 (hc.2 _ hl).1

end Plane

namespace Route
variable {α : Type} {x : α} {a b : List α} {P : α → α → Prop}

/-- Stop before leaving the last dart of the containing path. This tests
the intermediate vertices of the small path, including the first arrival
and excluding its terminal arrival. -/
def Stops (small large : List α) : Prop :=
  ∀ i j, List.IsInfix [i,j] small → large.getLast? ≠ some i

theorem Along.infix (h : Along P a) (e : List.IsInfix b a) : Along P b :=
  fun i j he => h i j (he.trans e)

private theorem follow_tail (hfun : ∀ {i j k}, P i j → P i k → j = k)
    (h : Along P (x :: a)) (g : Along P (x :: b)) (e : Stops (x :: a) (x :: b)) :
    List.IsPrefix (x :: a) (x :: b) := by
  induction a generalizing x b with
  | nil => exact ⟨b,rfl⟩
  | cons y ys ih =>
    cases b with
    | nil => exact (e x y ⟨[],ys,rfl⟩ rfl).elim
    | cons z zs =>
      obtain rfl := hfun h.first g.first
      have es : Stops (y :: ys) (y :: zs) := by
        intro i j he
        have := e i j (List.infix_cons he)
        rw [List.getLast?_cons_of_ne_nil (by simp)] at this
        exact this
      obtain ⟨t,ht⟩ := ih h.tail g.tail es
      exact ⟨t, by rw [List.cons_append, ht]⟩

theorem linear_factor (hfun : ∀ {i j k}, P i j → P i k → j = k)
    (h : Along P (x :: a)) (g : Along P b) (hx : x ∈ b) (e : Stops (x :: a) b) :
    List.IsInfix (x :: a) b := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
  have he : Stops (x :: a) (x :: v) := by
    intro i j hi
    have := e i j hi
    rw [List.getLast?_append, List.getLast?_cons, Option.some_or] at this
    rw [List.getLast?_cons]
    exact this
  have hg : Along P (x :: v) := g.infix List.infix_append_right
  exact (follow_tail (P := P) hfun h hg he).isInfix.trans List.infix_append_right

end Route

namespace PartialShape
variable {E : Type} {G : Plane E} (p : PartialShape G) {u v : Side E} {s : Shape E}

/-- A linear subpath stays on the selected side of the containing expansion
provided it never continues past its terminal pole. -/
theorem restrict_side (hf : G.FollowsRotation) (hv : v = p.left ∨ v = p.right)
    (hx : u.start ∈ v.darts) (hs : Route.Along G.Successor u.darts)
    (he : Route.Stops u.darts v.darts) (hi : u.Inherited s p.shape)
    {t : PathType} (ht : Admissible t (v.word p.shape)) :
    List.IsInfix (u.word s) (v.word p.shape) ∧ Admissible t (u.word s) ∧
    caps (u.word s) ≤ caps (v.word p.shape) := by
  have hg : Route.Along G.Successor G.outer := by
    intro i j hij
    apply hf G.outer (by simp) i j
    simpa using Route.along_rotate [] G.outer i j (by simpa using hij)
  have hc : List.IsInfix v.darts G.outer := by
    rw [p.cut]
    rcases hv with rfl | rfl
    · exact List.infix_append_right
    · exact List.infix_append_left
  have hh := Route.linear_factor (P := G.Successor) p.partition.successor_unique
    hs (hg.infix hc) hx he
  exact Side.inherit_linear hh hi ht

end PartialShape

end ConvexOrthogonal

