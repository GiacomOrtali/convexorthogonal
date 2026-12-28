import ConvexOrthogonal.SeriesParallel.ParallelPorts

/-! §4.3, le:26. Three consecutive blocks at one pole. Because the
exterior is nonempty, degree four and the unit size of every sector
follow already from the order test. Grouping the first two or the last
two blocks constructs a genuine intermediate pole record. -/
namespace ConvexOrthogonal.PortRecord
open Letter
variable {D : Type} {u v w p q : PoleSpec D}

/-- The order immediately following the nonempty outside block. This
is X,Y,Z at v and Z,Y,X at u. -/
def Triple (a : PortRecord u) (b : PortRecord v) (c : PortRecord w)
    (s : PortRecord p) : Prop :=
  s.block = a.block ++ b.block ++ c.block ∧
  a.rest = b.block ++ c.block ++ s.rest ∧
  b.rest = c.block ++ s.rest ++ a.block ∧
  c.rest = s.rest ++ a.block ++ b.block

namespace Triple
variable {a : PortRecord u} {b : PortRecord v} {c : PortRecord w}
  {s : PortRecord p} {m : PortRecord q}

private theorem ones {l : List Nat} (h : ∀ i ∈ l, 0 < i) :
    l.length ≤ l.sum ∧ (l.length = l.sum → l = List.replicate l.length 1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hl,he⟩ := ih (fun x hx => h x (by simp [hx]))
    have := h i (by simp)
    rw [List.length_cons,List.sum_cons]
    refine ⟨by omega,fun heq => ?_⟩
    rw [List.replicate_succ,← he (by omega),show i = 1 by omega]

theorem unit (a : PortRecord u) (ha : a.order.length = 4) :
    a.sectors = [1,1,1,1] := by
  have len : a.sectors.length = 4 := a.sizes.trans ha
  have := (ones a.positive).2 (len.trans a.total.symm)
  rw [len] at this
  exact this

theorem lengths (h : a.Triple b c s) :
    a.block.length = 1 ∧ b.block.length = 1 ∧ c.block.length = 1 ∧
    s.rest.length = 1 ∧ s.block.length = 3 := by
  have := a.block_pos
  have := b.block_pos
  have := c.block_pos
  have hs : 0 < s.rest.length := by
    rw [s.rest_perm.length_eq]; exact List.length_pos_iff.mpr p.outside_ne
  have ht := s.degree_le_four
  rw [order,List.length_append] at ht
  have hb := congrArg List.length h.1
  simp only [List.length_append] at hb
  omega

theorem sectors (h : a.Triple b c s) :
    a.sectors = [1,1,1,1] ∧ b.sectors = [1,1,1,1] ∧
    c.sectors = [1,1,1,1] ∧ s.sectors = [1,1,1,1] := by
  obtain ⟨la,lb,lc,lr,ls⟩ := h.lengths
  refine ⟨unit a ?_,unit b ?_,unit c ?_,unit s ?_⟩
  · simp [order,h.2.1,la,lb,lc,lr]
  · simp [order,h.2.2.1,la,lb,lc,lr]
  · simp [order,h.2.2.2,la,lb,lc,lr]
  · simp [order,ls,lr]

theorem alpha_values (h : a.Triple b c s) :
    a.alpha = 4 ∧ b.alpha = 4 ∧ c.alpha = 4 ∧ s.alpha = 2 := by
  obtain ⟨la,lb,lc,_,ls⟩ := h.lengths
  obtain ⟨ha,hb,hc,hs⟩ := h.sectors
  simp [alpha,la,lb,lc,ls,ha,hb,hc,hs]

private theorem parallel_of_blocks
    (block : s.block = a.block ++ b.block)
    (first : a.rest = b.block ++ s.rest) (second : b.rest = s.rest ++ a.block)
    (len : s.order.length = 4) : a.Parallel b s (some T) := by
  have ha := unit a (by simpa only [order,block,first,List.append_assoc] using len)
  have hb := unit b (by
    simp only [order,block,second,List.length_append] at len ⊢
    omega)
  have hs := unit s len
  have la := a.block_pos
  have lb := b.block_pos
  have lr : 0 < s.rest.length := by
    rw [s.rest_perm.length_eq]; exact List.length_pos_iff.mpr p.outside_ne
  rw [order,block,List.length_append,List.length_append] at len
  have cases : (a.block.length = 1 ∧ b.block.length = 1) ∨
      (a.block.length = 1 ∧ b.block.length = 2) ∨
      (a.block.length = 2 ∧ b.block.length = 1) := by omega
  refine ⟨block,first,second,ha.trans hs.symm,?_,?_⟩ <;>
    rcases cases with ⟨la,lb⟩ | ⟨la,lb⟩ | ⟨la,lb⟩ <;>
    simp only [insideSectors,outsideSectors,block,List.length_append,la,lb,ha,hb,hs] <;> rfl

private def group (tail : List D)
    (ea : a.rest = b.block ++ tail) (eb : b.rest = tail ++ a.block)
    (len : a.order.length = 4) (ne : tail ≠ []) :
    (q : PoleSpec D) × {m : PortRecord q // a.Parallel b m (some T) ∧ m.rest = tail} := by
  have he : a.order = (a.block ++ b.block) ++ tail := by rw [order,ea,List.append_assoc]
  let q : PoleSpec D := {
    inside := a.block ++ b.block, outside := tail
    inside_ne := by
      intro h
      have hh := congrArg List.length h
      rw [List.length_append,List.length_nil] at hh
      have := a.block_pos
      omega
    outside_ne := ne, distinct := he ▸ a.nodup }
  let m : PortRecord q := {
    block := a.block ++ b.block, rest := tail, sectors := a.sectors
    block_perm := .refl _, rest_perm := .refl _
    sizes := a.sizes.trans (congrArg List.length he)
    positive := a.positive, total := a.total }
  have hm : m.order.length = 4 := (congrArg List.length he).symm.trans len
  exact ⟨q,m,parallel_of_blocks rfl ea eb hm,rfl⟩

/-- At v the first two child blocks make the intermediate expansion. -/
def firstTwo (h : a.Triple b c s) :
    (q : PoleSpec D) × {m : PortRecord q //
      a.Parallel b m (some T) ∧ m.Parallel c s (some T)} := by
  obtain ⟨la,lb,lc,lr,ls⟩ := h.lengths
  obtain ⟨q,m,hm,ht⟩ := group (a:=a) (b:=b) (c.block ++ s.rest)
    (by rw [h.2.1,List.append_assoc]) h.2.2.1
    (by simp [order,h.2.1,la,lb,lc,lr])
    (by apply List.length_pos_iff.mp; simp [lc,lr])
  exact ⟨q,m,hm,parallel_of_blocks (by rw [hm.blocks,h.1]) ht
    (by rw [hm.blocks,h.2.2.2,List.append_assoc]) (by simp [order,ls,lr])⟩

theorem first_two (h : a.Triple b c s) :
    ∃ (q : PoleSpec D) (m : PortRecord q),
      a.Parallel b m (some T) ∧ m.Parallel c s (some T) := by
  obtain ⟨q,m,h₁,h₂⟩ := h.firstTwo
  exact ⟨q,m,h₁,h₂⟩

/-- At u the same intermediate expansion consists of the last two blocks. -/
def lastTwo (h : a.Triple b c s) :
    (q : PoleSpec D) × {m : PortRecord q //
      b.Parallel c m (some T) ∧ a.Parallel m s (some T)} := by
  obtain ⟨la,lb,lc,lr,ls⟩ := h.lengths
  obtain ⟨q,m,hm,ht⟩ := group (a:=b) (b:=c) (s.rest ++ a.block)
    (by rw [h.2.2.1,List.append_assoc]) h.2.2.2
    (by simp [order,h.2.2.1,la,lb,lc,lr])
    (by apply List.length_pos_iff.mp; simp [lr,la])
  exact ⟨q,m,hm,parallel_of_blocks (by rw [hm.blocks,h.1,List.append_assoc])
    (by rw [hm.blocks,h.2.1]) ht (by simp [order,ls,lr])⟩

theorem last_two (h : a.Triple b c s) :
    ∃ (q : PoleSpec D) (m : PortRecord q),
      b.Parallel c m (some T) ∧ a.Parallel m s (some T) := by
  obtain ⟨q,m,h₁,h₂⟩ := h.lastTwo
  exact ⟨q,m,h₁,h₂⟩

variable {t r : Option Letter}

theorem of_first_two (h : a.Parallel b m t) (k : m.Parallel c s r) :
    a.Triple b c s ∧ t = some T ∧ r = some T := by
  have tri : a.Triple b c s := by
    refine ⟨by rw [k.blocks,h.blocks],?_,?_,?_⟩
    · rw [h.first,k.first,List.append_assoc]
    · rw [h.second,k.first]
    · rw [k.second,h.blocks,List.append_assoc]
  have lm : m.order.length = 4 := by
    obtain ⟨la,lb,lc,lr,_⟩ := tri.lengths
    simp [order,h.blocks,k.first,la,lb,lc,lr]
  have ls : s.order.length = 4 := by
    obtain ⟨_,_,_,lr,ls⟩ := tri.lengths
    simp [order,ls,lr]
  exact ⟨tri,h.unique (parallel_of_blocks h.blocks h.first h.second lm),
    k.unique (parallel_of_blocks k.blocks k.first k.second ls)⟩

theorem of_last_two (h : b.Parallel c m t) (k : a.Parallel m s r) :
    a.Triple b c s ∧ t = some T ∧ r = some T := by
  have tri : a.Triple b c s := by
    refine ⟨by rw [k.blocks,h.blocks,List.append_assoc],?_,?_,?_⟩
    · rw [k.first,h.blocks]
    · rw [h.first,k.second,List.append_assoc]
    · rw [h.second,k.second]
  have lm : m.order.length = 4 := by
    obtain ⟨la,lb,lc,lr,_⟩ := tri.lengths
    simp [order,h.blocks,k.second,la,lb,lc,lr]
  have ls : s.order.length = 4 := by
    obtain ⟨_,_,_,lr,ls⟩ := tri.lengths
    simp [order,ls,lr]
  exact ⟨tri,h.unique (parallel_of_blocks h.blocks h.first h.second lm),
    k.unique (parallel_of_blocks k.blocks k.first k.second ls)⟩

end Triple
end ConvexOrthogonal.PortRecord
