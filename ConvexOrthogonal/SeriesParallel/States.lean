import ConvexOrthogonal.Preliminaries.Counts

/-!
§2, Substitution and Port Records, and §4.1 `de:state`, `le:20`.
Darts are identifiers. Each pole specification fixes its incident darts and
their membership in the expansion, without fixing their order. A record
starts at the first dart of its block in counterclockwise order.
-/
namespace ConvexOrthogonal

structure PoleSpec (D : Type) where
  inside : List D
  outside : List D
  inside_ne : inside ≠ []
  outside_ne : outside ≠ []
  distinct : (inside ++ outside).Nodup

variable {D : Type} {p q : PoleSpec D}

structure PortRecord (p : PoleSpec D) where
  block : List D
  rest : List D
  sectors : List Nat
  block_perm : block.Perm p.inside
  rest_perm : rest.Perm p.outside
  sizes : sectors.length = (block ++ rest).length
  positive : ∀ a ∈ sectors, 0 < a
  total : sectors.sum = 4

namespace PortRecord

def order (r : PortRecord p) := r.block ++ r.rest

/-- Each sector follows its own dart, including the wraparound sector. -/
def entries (r : PortRecord p) := r.order.zip r.sectors

/-- The cuts may differ because membership marks are ignored. -/
def Compatible (r : PortRecord p) (s : PortRecord q) : Prop :=
  ∃ a b, r.entries = a ++ b ∧ s.entries = b ++ a

def insideSectors (r : PortRecord p) := r.sectors.take (r.block.length - 1)

def alpha (r : PortRecord p) := (r.sectors.drop (r.block.length - 1)).sum

/-- Local comparison with the pole data of a partial representation.
An outside sector is specified by its sum, leaving its subdivisions free. -/
def Matches (r : PortRecord p) (darts : List D) (angles : List Nat) (outer : Nat) : Prop :=
  r.block = darts ∧ r.insideSectors = angles ∧ r.alpha = outer

theorem order_perm (r : PortRecord p) : r.order.Perm (p.inside ++ p.outside) :=
  r.block_perm.append r.rest_perm

theorem nodup (r : PortRecord p) : r.order.Nodup := r.order_perm.symm.nodup p.distinct

theorem inside_add_alpha (r : PortRecord p) : r.insideSectors.sum + r.alpha = 4 := by
  unfold insideSectors alpha
  rw [← List.sum_append, List.take_append_drop, r.total]

theorem alpha_le_four (r : PortRecord p) : r.alpha ≤ 4 := by
  have := r.inside_add_alpha
  omega

private theorem length_le_sum {xs : List Nat} (h : ∀ a ∈ xs, 0 < a) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have ha := h a (by simp)
    specialize ih (fun b hb => h b (by simp [hb]))
    rw [List.sum_cons, List.length_cons]
    omega

theorem degree_le_four (r : PortRecord p) : r.order.length ≤ 4 := by
  rw [order, ← r.sizes, ← r.total]
  exact length_le_sum r.positive

theorem degree_lower (r : PortRecord p) : p.outside.length + 1 ≤ r.alpha := by
  apply Nat.le_trans _ (length_le_sum (xs := r.sectors.drop (r.block.length - 1))
    (fun a ha => r.positive a (List.mem_of_mem_drop ha)))
  rw [List.length_drop, r.sizes, List.length_append, r.block_perm.length_eq, r.rest_perm.length_eq]
  have hi := List.length_pos_iff.mpr p.inside_ne
  omega

theorem alpha_upper (r : PortRecord p) : r.alpha + p.inside.length ≤ 5 := by
  have h := length_le_sum (xs := r.insideSectors) (fun a ha =>
    r.positive a (List.mem_of_mem_take ha))
  have hi := List.length_pos_iff.mpr p.inside_ne
  have := r.inside_add_alpha
  have hlen : r.insideSectors.length = p.inside.length - 1 := by
    rw [insideSectors, List.length_take, r.sizes, List.length_append, r.block_perm.length_eq]
    omega
  omega

theorem alpha_of_single (r : PortRecord p) (h : p.inside.length = 1) : r.alpha = 4 := by
  simp [alpha, r.block_perm.length_eq, h, r.total]

end PortRecord

inductive PairType where
  | II | IO | OI
  deriving DecidableEq, Repr

def PairType.left : PairType → PathType | .OI => .O | _ => .I
def PairType.right : PairType → PathType | .IO => .O | _ => .I

/-- Individual realizability, independent of the graph and of the other path. -/
def Realizable (t : PathType) (s : Summary) : Prop := ∃ w, Admissible t w ∧ summary w = s

/-- §4.1 `de:state`. The two realizability conditions are separate. No joint
realization or finite table cost is required for a state. -/
structure State (u v : PoleSpec D) where
  portU : PortRecord u
  portV : PortRecord v
  kind : PairType
  L : Summary
  R : Summary
  realL : Realizable kind.left L
  realR : Realizable kind.right R
  balance : L.r + R.r + (2 - (portU.alpha : Int)) + (2 - (portV.alpha : Int)) = -4

theorem Realizable.inner {s : Summary} (h : Realizable .I s) : -1 ≤ s.r := by
  obtain ⟨w, hw, rfl⟩ := h
  exact inner_bound w hw.1

theorem Realizable.outer {s : Summary} (h : Realizable .O s) : -5 ≤ s.r ∧ s.r ≤ 1 := by
  obtain ⟨w, hw, rfl⟩ := h
  exact outer_bounds w hw.1 (hw.2 rfl)

theorem Realizable.lower {s : Summary} {t : PathType} (h : Realizable t s) : -5 ≤ s.r := by
  cases t with
  | I => have := h.inner; omega
  | O => exact h.outer.1

namespace State
variable {u v : PoleSpec D}

theorem rotation_sum (s : State u v) : s.L.r + s.R.r ≤ 0 := by
  have := s.portU.alpha_le_four
  have := s.portV.alpha_le_four
  have := s.balance
  omega

/-- `le:20` for every state, even those with no joint realization. -/
theorem rotation_bounds (s : State u v) :
    (-5 ≤ s.L.r ∧ s.L.r ≤ 5) ∧ (-5 ≤ s.R.r ∧ s.R.r ≤ 5) := by
  have := s.rotation_sum
  have := s.realL.lower
  have := s.realR.lower
  omega

theorem rotation_bounds_II (s : State u v) (h : s.kind = .II) :
    (-1 ≤ s.L.r ∧ s.L.r ≤ 1) ∧ (-1 ≤ s.R.r ∧ s.R.r ≤ 1) := by
  have h₁ := s.realL
  have h₂ := s.realR
  rw [h] at h₁ h₂
  have := Realizable.inner h₁
  have := Realizable.inner h₂
  have := s.rotation_sum
  omega

end State
end ConvexOrthogonal

