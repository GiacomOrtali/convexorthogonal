import ConvexOrthogonal.SeriesParallel.States

/-!
§4.1 `le:20`. A fixed finite code space for states. Its intentionally loose
bound is independent of the graph and of the type used for dart identifiers.
We prove injectivity without enumerating all states.
-/

namespace ConvexOrthogonal
namespace StateCode

private def limit : Nat → Nat
  | 0 => 1
  | n+1 => 1 + 5 * limit n

/-- Zero encodes the empty list. Each additional entry is a digit from 0 to 4. -/
private def digits : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + x + 5 * digits xs

private theorem digits_lt {n : Nat} {xs : List Nat} (hlen : xs.length ≤ n)
    (hsmall : ∀ a ∈ xs, a ≤ 4) : digits xs < limit n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using hlen
    subst xs
    decide
  | succ n ih =>
    cases xs with
    | nil => simp [digits, limit]; omega
    | cons x xs =>
      simp only [List.length_cons] at hlen
      have hx := hsmall x (by simp)
      have := ih (xs := xs) (by omega) (fun a ha => hsmall a (by simp [ha]))
      rw [digits, limit]
      omega

private theorem digits_inj {xs ys : List Nat} (hx : ∀ a ∈ xs, a ≤ 4)
    (hy : ∀ a ∈ ys, a ≤ 4) (h : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [digits] at * <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => simp [digits] at h
    | cons y ys =>
      have hx₀ := hx x (by simp)
      have hy₀ := hy y (by simp)
      rw [digits, digits] at h
      have he : x = y := by omega
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨he, ih (fun a ha => hx a (by simp [ha]))
        (fun a ha => hy a (by simp [ha])) (by omega)⟩

private def pack {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val + m * b.val, by
    have := Nat.mul_le_mul_left m b.isLt
    rw [Nat.mul_succ] at this
    omega⟩

private theorem pack_inj {m n : Nat} {x x' : Fin m} {y y' : Fin n}
    (h : pack x y = pack x' y') : x = x' ∧ y = y' := by
  have he : x.val + m * y.val = x'.val + m * y'.val := congrArg Fin.val h
  have hx := congrArg (· % m) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at hx
  have hm : 0 < m := Nat.zero_lt_of_lt x.isLt
  have hy : m * y.val = m * y'.val := by omega
  exact ⟨Fin.ext hx, Fin.ext (Nat.mul_left_cancel hm hy)⟩

variable {D : Type} {p : PoleSpec D}

private theorem sector_bound (xs : List Nat) (a : Nat) (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with ha | ha
    · omega
    · have := ih ha; omega

private theorem sector_small (r : PortRecord p) : ∀ a ∈ r.sectors, a ≤ 4 := by
  intro a ha
  exact Nat.le_trans (sector_bound _ _ ha) (Nat.le_of_eq r.total)

section
variable [DecidableEq D]

private def positions (r : PortRecord p) : List Nat :=
  r.order.map (fun d => (p.inside ++ p.outside).idxOf d)

private theorem positions_small (r : PortRecord p) : ∀ a ∈ positions r, a ≤ 4 := by
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have hi := List.idxOf_lt_length_iff.mpr (r.order_perm.mem_iff.mp hd)
  rw [← r.order_perm.length_eq] at hi
  exact Nat.le_trans (Nat.le_of_lt hi) r.degree_le_four

private theorem recover_order (r : PortRecord p) :
    (positions r).map (fun i => (p.inside ++ p.outside)[i]?) = r.order.map some := by
  rw [positions, List.map_map]
  apply List.map_congr_left
  intro d hd
  have h := List.idxOf_lt_length_iff.mpr (r.order_perm.mem_iff.mp hd)
  simp only [Function.comp_apply, List.getElem?_eq_getElem h, List.getElem_idxOf h]

omit [DecidableEq D] in
private theorem map_some_inj {xs ys : List D} (h : xs.map some = ys.map some) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

private def port (r : PortRecord p) : Fin (781 * 781) :=
  pack (m := 781) (n := 781)
    ⟨digits (positions r), digits_lt (n := 4) (by simpa [positions] using r.degree_le_four)
      (positions_small r)⟩
    ⟨digits r.sectors, digits_lt (n := 4) (by rw [r.sizes]; exact r.degree_le_four)
      (sector_small r)⟩

private theorem port_inj {r s : PortRecord p} (h : port r = port s) : r = s := by
  obtain ⟨hi, hj⟩ := pack_inj h
  have hp := digits_inj (positions_small r) (positions_small s) (congrArg Fin.val hi)
  have hs := digits_inj (sector_small r) (sector_small s) (congrArg Fin.val hj)
  have ho : r.order = s.order := by
    apply map_some_inj
    rw [← recover_order r, ← recover_order s, hp]
  obtain ⟨hb, hr⟩ := List.append_inj ho
    (r.block_perm.length_eq.trans s.block_perm.length_eq.symm)
  cases r
  cases s
  simp only at hb hr hs
  subst_vars
  rfl

end

private def endCode : Option Letter → Fin 3
  | none => 0
  | some .T => 1
  | some .F => 2

private theorem end_inj {x y : Option Letter} (h : endCode x = endCode y) : x = y := by
  revert h
  cases x with
  | none => cases y with
    | none => decide
    | some b => cases b <;> decide
  | some a =>
    cases y with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

private def kindCode : PairType → Fin 3
  | .II => 0
  | .IO => 1
  | .OI => 2

private theorem kind_inj {x y : PairType} (h : kindCode x = kindCode y) : x = y := by
  revert h
  cases x <;> cases y <;> decide

private def short (s : Summary) (h : -5 ≤ s.r ∧ s.r ≤ 5) : Fin (11 * (3 * 3)) :=
  pack (m := 11) ⟨(s.r + 5).toNat, by omega⟩ (pack (endCode s.first) (endCode s.last))

private theorem short_inj {s t : Summary} {hs : -5 ≤ s.r ∧ s.r ≤ 5} {ht : -5 ≤ t.r ∧ t.r ≤ 5}
    (h : short s hs = short t ht) : s = t := by
  obtain ⟨hr, he⟩ := pack_inj h
  have hval : (s.r + 5).toNat = (t.r + 5).toNat := congrArg Fin.val hr
  have heq : s.r = t.r := by omega
  have hf := end_inj (pack_inj he).1
  have hl := end_inj (pack_inj he).2
  cases s
  cases t
  simp only at heq hf hl
  subst_vars
  rfl

/-- Two port records, one pair type, two summaries. -/
def bound : Nat := ((781 * 781) * (781 * 781)) * (3 * (99 * 99))

variable {u v : PoleSpec D}
section
variable [DecidableEq D]

def encode (s : State u v) : Fin bound :=
  pack (pack (port s.portU) (port s.portV))
    (pack (kindCode s.kind) (pack (short s.L s.rotation_bounds.1) (short s.R s.rotation_bounds.2)))

theorem encode_injective : Function.Injective (encode (u := u) (v := v)) := by
  intro s t h
  obtain ⟨hp, ht⟩ := pack_inj h
  have hu := port_inj (pack_inj hp).1
  have hv := port_inj (pack_inj hp).2
  have hk := kind_inj (pack_inj ht).1
  have hl := short_inj (pack_inj (pack_inj ht).2).1
  have hr := short_inj (pack_inj (pack_inj ht).2).2
  cases s
  cases t
  simp only at hu hv hk hl hr
  subst_vars
  rfl

end

/-- `le:20`, O(1) states. This code bound holds for every pole specification,
without assuming an effective equality test on the underlying dart type. -/
theorem constant_bound (u v : PoleSpec D) :
    ∃ f : State u v → Fin bound, Function.Injective f := by
  classical
  exact ⟨encode, encode_injective⟩

end StateCode
end ConvexOrthogonal

