import ConvexOrthogonal.PlaneGraphs.Solver

/-! §3.4. The supplies sum to zero by Euler's identity on G*. -/
namespace ConvexOrthogonal.Layout.Index
variable {D V C F : Type*} {G : Layout D} (I : G.Index V C F)

theorem unique_outer (hne : G.outer ≠ []) : ∃! q, I.kind q = .O := by
  obtain ⟨q,hq⟩ := (I.face_lists (.O, G.outer)).mp (by simp [faces])
  obtain ⟨kind, l⟩ := Prod.mk.inj hq
  refine ⟨q, kind, ?_⟩
  intro r hr
  have hr' := (I.face_lists _).mpr ⟨r,rfl⟩
  simp [faces, hr] at hr'
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (l.symm ▸ hd : d ∈ (I.boundary q).map I.name)
  have hx' : I.name x ∈ (I.boundary r).map I.name := by rw [hr']; exact hd
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hx'
  have xy := I.unique he
  subst y
  exact ((I.on_face _ _).mp hy).symm.trans ((I.on_face _ _).mp hx)

variable [Fintype V] [Fintype C] [Fintype F]

omit [Fintype F] in
/-- Every corner contributes to the degree of exactly one vertex. -/
theorem sum_degrees :
    ∑ v, ((I.corners v).length : ℤ) = (Fintype.card C : ℤ) := by
  classical
  have eq (v) : ((I.corners v).length : ℤ) =
      ∑ c, if I.owner c = v then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    have own : Finset.univ.filter (fun c => I.owner c = v) = (I.corners v).toFinset := by
      ext c
      simp [I.at_vertex]
    simp [own, List.toFinset_card_of_nodup (I.v_unique v)]
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp

/-- With one corner per dart, the Euler equation is written with both
sides multiplied by two. -/
theorem total_supply (hne : G.outer ≠ [])
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    ∑ x, I.supply x = 0 := by
  classical
  obtain ⟨q, hq, uniq⟩ := I.unique_outer hne
  have face (y) : -(I.kind y).signed 4 = (if y = q then 8 else 0) - 4 := by
    by_cases h : y = q
    · subst y
      simp [hq, PathType.signed]
    · have hI : I.kind y = .I := by
        cases he : I.kind y with
        | I => rfl
        | O => exact (h (uniq _ he)).elim
      simp [h, hI, PathType.signed]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [supply, Sum.elim_inl, Sum.elim_inr, face, Finset.sum_sub_distrib,
    ← Finset.mul_sum, I.sum_degrees]
  simp
  omega

end ConvexOrthogonal.Layout.Index
