import ConvexOrthogonal.GeneralBiconnected.DirectScan

/-! §5.4 le:compatible-R-oracle. Fix a reference edge and an order
of its poles. One table visits only cubically many branches, including
the rejected choices. Each call uses its own query-network. -/
namespace ConvexOrthogonal.SPQR.Mixed.Independent
open External

variable {S : Solver} {K : Rounder}

theorem direct_table (hs : VanDenBrand S) (hk : KangPayor K) (extra : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
        {u v : PoleSpec (Dart E)} {W : Plane (Direction D.tree)}
        [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq J]
        (P : Scripts J L d u v) (sub : Inputs L d),
      W.Partitions → Scripts.Located P W → d ∈ W.edges → ∀ t : ℕ,
      t ≤ Scripts.trials P sub * Machine.componentTime S K (1000 * W.edges.length) +
        Scripts.directAttempts P sub * (extra * W.edges.length) →
      (t : ℝ) ≤ C * (W.edges.length : ℝ)^(4+ε) := by
  obtain ⟨C,nn,price⟩ := (Machine.component_almost hs hk).scale 1000 ε pos
  refine ⟨Scripts.directFactor * (C + extra),by positivity,?_⟩
  intro N E V J D d L u v W _ _ _ P sub part loc mem t ht
  let m := W.edges.length
  have one : (1:ℝ) ≤ m := by exact_mod_cast List.length_pos_of_mem mem
  have high : (m : ℝ) ≤ (m : ℝ)^(1+ε) :=
    (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le one (le_add_of_nonneg_right pos.le))
  have step : ((Machine.componentTime S K (1000*m) + extra*m : ℕ) : ℝ) ≤
      (C + extra) * (m : ℝ)^(1+ε) := by
    rw [Nat.cast_add,Nat.cast_mul,add_mul]
    exact add_le_add (price m) (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _))
  have charge : t ≤ Scripts.directFactor * m^3 *
      (Machine.componentTime S K (1000*m) + extra*m) := by
    refine ht.trans ?_
    have a := Scripts.direct_le P sub part loc mem
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Scripts.trials_le_direct P sub).trans a))
      (Nat.mul_le_mul_right _ a)
  have size : (m : ℝ)^(4+ε) = (m : ℝ)^3 * (m : ℝ)^(1+ε) := by
    rw [show (4:ℝ)+ε = (↑(3:ℕ) : ℝ) + (1+ε) by norm_num; ring,
      Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),Real.rpow_natCast]
  refine (Nat.cast_le (α := ℝ) |>.mpr charge).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul Scripts.directFactor,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left step (by positivity)).trans ?_
  change _ ≤ _ * (m : ℝ)^(4+ε)
  rw [size]
  exact le_of_eq (by ring)

/-- Execute the actual scan, charging all pre-flow filters too. -/
theorem solve_table (hs : VanDenBrand S) (hk : KangPayor K) (extra : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
        {u v : PoleSpec (Dart E)} {W : Plane (Direction D.tree)}
        [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq J]
        (P : Scripts J L d u v) (sub : Inputs L d),
      W.Partitions → Scripts.Located P W → d ∈ W.edges → Scripts.Compact P W.edges.length →
      ∃ t, rows S K W.edges.length P sub t ∧
        ((t + Scripts.directAttempts P sub * (extra * W.edges.length) : ℕ) : ℝ) ≤
          C * (W.edges.length : ℝ)^(4+ε) := by
  obtain ⟨C,nn,bound⟩ := direct_table hs hk extra pos
  refine ⟨C,nn,?_⟩
  intro N E V J D d L u v W _ _ _ P sub part loc mem small
  obtain ⟨t,run,price⟩ := solve_rows hs hk P sub small
  exact ⟨t,run,bound P sub part loc mem _ (Nat.add_le_add_right price _)⟩

end ConvexOrthogonal.SPQR.Mixed.Independent
