import ConvexOrthogonal.SeriesParallel.SeriesJunction

/-!
# §4.3, le:25. The two blocks at a pole

The first block is the one immediately following the darts outside the
parent. Thus the arguments are B,A at u and A,B at v. The records specify
every sector, even those between consecutive darts of the exterior block.
-/
namespace ConvexOrthogonal.PortRecord
variable {D : Type} {u v w : PoleSpec D}

def outsideSectors (c : PortRecord w) : List Nat := c.sectors.drop (c.block.length - 1)

/-- Complete local test in the chosen order. The turn t is the sector
of the newly bounded face. -/
structure Parallel (a : PortRecord u) (b : PortRecord v) (c : PortRecord w)
    (t : Option Letter) : Prop where
  blocks : c.block = a.block ++ b.block
  first : a.rest = b.block ++ c.rest
  second : b.rest = c.rest ++ a.block
  origin : a.sectors = c.sectors
  cut : c.sectors = (a.insideSectors ++ [ticks t]) ++ (b.insideSectors ++ c.outsideSectors)
  shift : b.sectors = (b.insideSectors ++ c.outsideSectors) ++ (a.insideSectors ++ [ticks t])

namespace Parallel
variable {a : PortRecord u} {b : PortRecord v} {c : PortRecord w} {t : Option Letter}

theorem compatible (h : a.Parallel b c t) :
    a.Compatible b ∧ a.entries = c.entries ∧ b.Compatible c := by
  let x := a.block.zip (a.insideSectors ++ [ticks t])
  let y := (b.block ++ c.rest).zip (b.insideSectors ++ c.outsideSectors)
  have ex : a.entries = x ++ y := by
    rw [entries,order,h.first,h.origin,h.cut,List.zip_append (by simp [a.inside_length])]
  have ey : b.entries = y ++ x := by
    rw [entries,order,h.second,← List.append_assoc,h.shift]
    have len : (b.block ++ c.rest).length = (b.insideSectors ++ c.outsideSectors).length := by
      have := c.block_pos
      simp only [outsideSectors,List.length_append,List.length_drop,c.sizes] at *
      have := b.inside_length
      omega
    rw [List.zip_append len]
  have ec : a.entries = c.entries := by
    rw [entries,entries,order,order,h.first,h.blocks,h.origin,List.append_assoc]
  exact ⟨⟨x,y,ex,ey⟩,ec,⟨y,x,ey,ec.symm.trans ex⟩⟩

theorem inside (h : a.Parallel b c t) :
    c.insideSectors = a.insideSectors ++ [ticks t] ++ b.insideSectors := by
  have len : (a.insideSectors ++ [ticks t] ++ b.insideSectors).length = c.block.length - 1 := by
    rw [h.blocks,List.length_append,List.length_append,List.length_append,List.length_singleton]
    have := a.inside_length
    have := b.inside_length
    omega
  unfold insideSectors
  rw [h.cut,← List.append_assoc (a.insideSectors ++ [ticks t]), List.take_left' len]
  rfl

theorem balance (h : a.Parallel b c t) : c.alpha + ticks t + 4 = a.alpha + b.alpha := by
  have hs := c.inside_add_alpha
  rw [h.inside,List.sum_append,List.sum_append,List.sum_singleton] at hs
  have := a.inside_add_alpha
  have := b.inside_add_alpha
  omega

theorem unique {s} (h : a.Parallel b c t) (k : a.Parallel b c s) : t = s := by
  have e := h.inside.symm.trans k.inside
  have eq : ticks t = ticks s := by simpa using e
  have exactTurn (z : Option Letter) : z = none ∨ z = some .T ∨ z = some .F := by
    rcases z with _ | (_ | _) <;> simp
  rcases exactTurn t with rfl | rfl | rfl <;> rcases exactTurn s with rfl | rfl | rfl <;>
    first | rfl | exact absurd eq (by decide)

theorem angle (h : a.Parallel b c t) : 2 ≤ c.alpha ∧ c.alpha ≤ 3 := by
  have ho := List.length_pos_iff.mpr w.outside_ne
  have := c.degree_lower
  have := c.alpha_upper
  have len := c.block_perm.length_eq
  rw [h.blocks,List.length_append] at len
  have := a.block_pos
  have := b.block_pos
  omega

/-- All six choices of Fig. p2-sectors, grouping the two alternatives
for a three-dart pole with a unit intervening sector. -/
theorem cases_at_pole (h : a.Parallel b c t) :
    (u.inside.length = 1 ∧ v.inside.length = 1 ∧ w.outside.length = 1 ∧
      ((ticks t = 1 ∧ c.alpha = 3) ∨ (ticks t = 2 ∧ c.alpha = 2))) ∨
    (u.inside.length = 1 ∧ v.inside.length = 1 ∧ w.outside.length = 2 ∧
      ticks t = 1 ∧ c.alpha = 3) ∨
    (u.inside.length = 2 ∧ v.inside.length = 1 ∧ w.outside.length = 1 ∧
      ticks t = 1 ∧ c.alpha = 2) ∨
    (u.inside.length = 1 ∧ v.inside.length = 2 ∧ w.outside.length = 1 ∧
      ticks t = 1 ∧ c.alpha = 2) := by
  have ha := List.length_pos_iff.mpr u.inside_ne
  have hb := List.length_pos_iff.mpr v.inside_ne
  have ho := List.length_pos_iff.mpr w.outside_ne
  have size := c.block_perm.length_eq
  rw [h.blocks,List.length_append,a.block_perm.length_eq,b.block_perm.length_eq] at size
  have := c.degree_lower
  have := c.alpha_upper
  have := a.alpha_upper
  have := b.alpha_upper
  have := h.balance
  have := ticks_cast t
  have := sectorSize_bounds t
  by_cases ea : u.inside.length = 1
  · have := a.alpha_of_single ea
    by_cases eb : v.inside.length = 1
    · have := b.alpha_of_single eb
      omega
    · omega
  · omega

end Parallel
end ConvexOrthogonal.PortRecord
