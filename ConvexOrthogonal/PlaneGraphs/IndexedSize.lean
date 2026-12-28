import ConvexOrthogonal.PlaneGraphs.SubIndex

/-! §3.4. Numerical parameters of the indexed network, including
the capacity-zero reverse arcs at vertices of degree greater than two. -/

namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D : Type} {G : Layout D} (I : G.Indices)

theorem paid_degree {c} (hc : c ∈ I.paid) : I.degree c = 2 := by
  have hd := List.mem_map_of_mem (f := I.name) hc
  rw [I.paid_list] at hd
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hd
  have hv : [p.1,p.2] ∈ G.vertices :=
    List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨v,hv⟩ := (I.vertex_lists _).mp hv
  have hin : c ∈ I.corners v := by
    rw [← List.mem_map_of_injective I.unique, hv]
    exact hm
  unfold degree
  rw [(I.at_vertex _ _).mp hin, ← List.length_map (f := I.name), hv]
  rfl

theorem arc_data (e) : (I.cap e = 0 ∨ I.cap e = 1) ∧ (I.net.cost e = 0 ∨ I.net.cost e = 1) := by
  rcases e with c | c | c | c
  · exact ⟨.inr rfl, .inl rfl⟩
  · change ((if I.degree c = 2 then 1 else 0 : ℤ) = 0 ∨ _) ∧
      ((if c ∈ I.paid then 1 else 0 : ℝ) = 0 ∨ _)
    constructor
    · by_cases h : I.degree c = 2
      · exact .inr (ite_eq_left h)
      · exact .inl (ite_eq_right h)
    · by_cases h : c ∈ I.paid
      · exact .inr (ite_eq_left h)
      · exact .inl (ite_eq_right h)
  · exact ⟨.inr rfl, .inl rfl⟩
  · exact ⟨.inr rfl, .inl rfl⟩

/-- Every virtual vertex contributes precisely two charged unit arcs. -/
theorem gamma_eq : I.net.gamma I.cap = (G.gamma : ℝ) := by
  let a : D → Angular := fun _ => ⟨1,1⟩
  have val := I.value a (fun _ => 1) (fun _ => 1)
  have cmp : I.net.gamma I.cap =
      I.net.value (lift (assign (a ∘ I.name) (fun _ => 1) (fun _ => 1))) := by
    unfold Network.gamma Network.value
    apply Finset.sum_congr rfl
    intro e _
    rcases e with c | c | c | c
    · rfl
    · by_cases h : c ∈ I.paid
      · have he : I.cap (.inr (.inl c)) = 1 := ite_eq_left (I.paid_degree h)
        unfold lift
        rw [he]
        rfl
      · have hz : I.net.cost (.inr (.inl c)) = 0 := ite_eq_right h
        rw [hz, zero_mul, zero_mul]
    · rfl
    · rfl
  rw [cmp, val]
  unfold cost Layout.gamma
  induction G.virtual with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, ih, List.length_cons]
    simp [Angular.cost,a]
    ring

theorem positive_supply_bound (hne : G.outer ≠ []) :
    Network.excess I.supply ≤ 4 + 2 * (G.corners : ℤ) := by
  obtain ⟨q,hq,uniq⟩ := I.unique_outer hne
  have hface (y) : max (-(I.kind y).signed 4) 0 = if y = q then 4 else 0 := by
    by_cases h : y = q
    · subst y
      simp [hq, PathType.signed]
    · have hI : I.kind y = .I := by
        cases he : I.kind y with
        | I => rfl
        | O => exact (h (uniq _ he)).elim
      simp [h, hI, PathType.signed]
  have hdeg : (∑ v, max (2 * ((I.corners v).length : ℤ) - 4) 0) ≤
      2 * (G.corners : ℤ) := by
    have eq : (G.corners : ℤ) = ∑ v, ((I.corners v).length : ℤ) := by
      simp only [I.sum_degrees, CornerIx, Fintype.card_fin, Layout.corners]
    rw [eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    omega
  rw [Network.excess, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [supply, Sum.elim_inl, Sum.elim_inr, hface]
  simp
  omega

end ConvexOrthogonal.Layout.Index
