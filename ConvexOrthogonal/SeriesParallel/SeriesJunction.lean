import ConvexOrthogonal.SeriesParallel.Ports

/-!
§4.2, le:24. At a series junction each child's outside darts are
precisely the other child's block. Cyclic agreement of the *full* port
records determines both block orders and both intervening turns.
We use the convention that the sector after the last A dart precedes
the first B dart, hence contributes to R. The other one contributes to L.
-/

namespace ConvexOrthogonal.PortRecord
variable {D : Type} {u v : PoleSpec D} {a : PortRecord u} {b : PortRecord v}

def ticks (t : Option Letter) : Nat := (sectorSize t).toNat

theorem ticks_cast (t : Option Letter) : (ticks t : Int) = sectorSize t := by
  have := sectorSize_bounds t
  unfold ticks
  omega

private theorem turn_exists (n : Nat) (h : 1 ≤ n) (k : n ≤ 3) :
    ∃ t, ticks t = n := by
  have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨some .T,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some .F,rfl⟩

private theorem ticks_inj {t s : Option Letter} (h : ticks t = ticks s) : t = s := by
  have split (t : Option Letter) : t = none ∨ t = some .T ∨ t = some .F := by
    rcases t with _ | (_ | _) <;> simp
  rcases split t with rfl | rfl | rfl <;> rcases split s with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem block_pos (a : PortRecord u) : 0 < a.block.length := by
  rw [a.block_perm.length_eq]
  exact List.length_pos_iff.mpr u.inside_ne

theorem inside_length (a : PortRecord u) : a.insideSectors.length + 1 = a.block.length := by
  have := a.block_pos
  rw [insideSectors, List.length_take, a.sizes, List.length_append]
  omega

def Junction (a : PortRecord u) (b : PortRecord v) (l r : Option Letter) : Prop :=
  a.rest = b.block ∧ b.rest = a.block ∧
  a.sectors = (a.insideSectors ++ [ticks r]) ++ (b.insideSectors ++ [ticks l]) ∧
  b.sectors = (b.insideSectors ++ [ticks l]) ++ (a.insideSectors ++ [ticks r])

variable {l r : Option Letter}

theorem Junction.compatible (h : a.Junction b l r) : a.Compatible b := by
  refine ⟨a.block.zip (a.insideSectors ++ [ticks r]),
    b.block.zip (b.insideSectors ++ [ticks l]), ?_, ?_⟩
  · rw [entries, order, h.1, h.2.2.1, List.zip_append (by simp [a.inside_length])]
  · rw [entries, order, h.2.1, h.2.2.2, List.zip_append (by simp [b.inside_length])]

theorem Junction.balance (h : a.Junction b l r) :
    a.insideSectors.sum + ticks r + b.insideSectors.sum + ticks l = 4 ∧
    a.alpha = ticks r + b.insideSectors.sum + ticks l ∧
    b.alpha = ticks l + a.insideSectors.sum + ticks r ∧
    ticks l + ticks r + 4 = a.alpha + b.alpha := by
  have := a.inside_add_alpha
  have := b.inside_add_alpha
  have total := a.total
  rw [h.2.2.1] at total
  simp only [List.sum_append, List.sum_singleton] at total
  omega

theorem Junction.unique {l' r' : Option Letter} (h : a.Junction b l r)
    (k : a.Junction b l' r') : l = l' ∧ r = r' := by
  have hr := List.append_inj (h.2.2.1.symm.trans k.2.2.1) (by simp)
  have hl := List.append_inj (h.2.2.2.symm.trans k.2.2.2) (by simp)
  exact ⟨ticks_inj (by simpa using hl.1), ticks_inj (by simpa using hr.1)⟩

private theorem first_block_bound {ap bp ar br x y : List D}
    (disj : ∀ d ∈ ap, d ∉ bp) (nonempty : 0 < bp.length)
    (ha : ap ++ ar = x ++ y) (hb : bp ++ br = y ++ x) : ap.length ≤ x.length := by
  rcases List.append_eq_append_iff.mp ha with ⟨z, rfl, _⟩ | ⟨z, rfl, rfl⟩
  · simp
  cases z with
  | nil => simp
  | cons d z =>
    obtain _ | ⟨e, es⟩ := bp
    · simp at nonempty
    have := (List.cons.inj hb).1
    subst e
    exact False.elim (disj d (by simp) (by simp))

private theorem last_sector {ss : List Nat} (a : PortRecord u)
    (hs : ss.length = a.block.length) (z : List Nat) (hz : a.sectors = ss ++ z) :
    ∃ n, ss = a.insideSectors ++ [n] ∧ 0 < n := by
  have hpos := a.block_pos
  generalize he : ss.reverse = rev
  cases rev with
  | nil =>
    have := congrArg List.length he
    simp only [List.length_reverse, List.length_nil] at this
    omega
  | cons n xs =>
    have hn : ss = xs.reverse ++ [n] := by
      simpa using congrArg List.reverse he
    have hlen : xs.reverse.length = a.block.length - 1 := by
      rw [hn, List.length_append, List.length_singleton] at hs
      omega
    refine ⟨n, ?_, a.positive n (by rw [hz, hn]; simp)⟩
    rw [insideSectors, hz, hn, List.append_assoc, List.take_left' hlen]

private theorem projections {x y : List (D × Nat)} (ha : a.entries = x ++ y) :
    a.order = x.map Prod.fst ++ y.map Prod.fst ∧
    a.sectors = x.map Prod.snd ++ y.map Prod.snd := by
  have hlen : a.sectors.length = a.order.length := a.sizes
  have da : a.entries.map Prod.fst = a.order :=
    List.map_fst_zip (Nat.le_of_eq hlen.symm)
  have sa : a.entries.map Prod.snd = a.sectors :=
    List.map_snd_zip (Nat.le_of_eq hlen)
  rw [ha, List.map_append] at da sa
  exact ⟨da.symm, sa.symm⟩

/-- At w the fact that A and B exhaust the incident darts is expressed
by `outside`. Cyclic equality forces the complementary assertion about
B's outside darts, with the exact counterclockwise order. -/
theorem Compatible.junction (h : a.Compatible b) (outside : a.rest.Perm b.block) :
    ∃ l r, a.Junction b l r := by
  obtain ⟨x, y, ha, hb⟩ := h
  obtain ⟨da, sa⟩ := projections ha
  obtain ⟨db, sb⟩ := projections hb
  have disj : ∀ d ∈ a.block, d ∉ b.block := by
    intro d hd he
    exact (List.nodup_append.mp a.nodup).2.2 d hd d (outside.mem_iff.mpr he) rfl
  have boundA := first_block_bound disj b.block_pos da db
  have boundB := first_block_bound (fun d hd he => disj d he hd) a.block_pos db da
  have hlen := congrArg List.length da
  simp only [order, List.length_append, outside.length_eq] at hlen
  have lenA : a.block.length = (x.map Prod.fst).length := by omega
  have lenB : b.block.length = (y.map Prod.fst).length := by omega
  obtain ⟨dax, day⟩ := List.append_inj da lenA
  obtain ⟨dby, dbx⟩ := List.append_inj db lenB
  obtain ⟨nr, sx, hr⟩ := last_sector a (by simp [lenA]) _ sa
  obtain ⟨nl, sy, hl⟩ := last_sector b (by simp [lenB]) _ sb
  rw [sx, sy] at sa sb
  have total := a.total
  rw [sa] at total
  simp only [List.sum_append, List.sum_singleton] at total
  obtain ⟨l, rfl⟩ := turn_exists nl hl (by omega)
  obtain ⟨r, rfl⟩ := turn_exists nr hr (by omega)
  exact ⟨l, r, day.trans dby.symm, dbx.trans dax.symm, sa, sb⟩

end ConvexOrthogonal.PortRecord

