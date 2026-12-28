import ConvexOrthogonal.Conclusions.InnerLayout

/-!
# Exact balances in the contracted network (§6)

The sum of divergences at the merged outer node is the negative sum
of its net angular values. All other equations survive unchanged.
-/
namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

def innerAssign (a : C → Angular) (p z : C → ℤ) : I.InnerArc → ℤ :=
  assign a p z ∘ Subtype.val

theorem inner_bounds (a : C → Angular) {p z : C → ℤ} (pad : I.Padded p z) :
    Bounds I.innerCap (I.innerAssign a p z) ↔ Bounds I.cap (assign a p z) := by
  constructor
  · intro h
    rintro (c | c | c | c)
    · exact h ⟨.inl c,trivial⟩
    · exact h ⟨.inr (.inl c),trivial⟩
    · cases e : I.ty c with
      | I => exact h ⟨.inr (.inr (.inl c)),e⟩
      | O =>
        change 0 ≤ p c ∧ p c ≤ 1
        simp [(pad c e).1]
    · cases e : I.ty c with
      | I => exact h ⟨.inr (.inr (.inr c)),e⟩
      | O =>
        change 0 ≤ z c ∧ z c ≤ 1
        simp [(pad c e).2]
  · exact fun h x => h x.val

variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype V] [Fintype C] [Fintype F]

private theorem inner_vertex (a : C → Angular) (p z : C → ℤ) (v) :
    I.innerNet.div (I.innerAssign a p z) (vertex v) =
      ((I.corners v).map (Angular.net ∘ a)).sum := by
  rw [innerNet,innerAssign,Network.collapse_div _ _ _ I.deleted_loops,I.aggregate_vertex,
    I.div_vertex]

private theorem inner_corner (a : C → Angular) (p z : C → ℤ) (c : I.InnerCorner) :
    I.innerNet.div (I.innerAssign a p z) (corner c) = I.innerSupply (corner c) ↔
      (I.ty c.val).signed (a c.val).net + p c.val = p (I.next c.val) + z c.val := by
  rw [innerNet,innerAssign,Network.collapse_div _ _ _ I.deleted_loops,I.aggregate_corner,
    I.div_corner]
  change _ = 0 ↔ _
  rw [c.property]
  simp [PathType.signed]
  omega

omit [Fintype V] [Fintype F] in
private theorem outer_sum (a : C → Angular) {p z : C → ℤ} (pad : I.Padded p z)
    (l : List C) (outer : ∀ c ∈ l, I.ty c = .O) :
    (l.map z).sum = 0 ∧
      (l.map (fun c => I.net.div (assign a p z) (corner c))).sum =
        -(l.map (Angular.net ∘ a)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨hz,hs⟩ := ih (fun i hi => outer i (by simp [hi]))
    have ht := outer c (by simp)
    have hn : I.ty (I.next c) = .O := by rwa [ty,I.same_face]
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,hz,hs]
    simp only [I.div_corner,
      (pad c ht).1,(pad c ht).2,(pad _ hn).1,ht,PathType.signed]
    omega

private theorem inner_collector (a : C → Angular) {p z : C → ℤ} (pad : I.Padded p z) (q : F) :
    I.innerNet.div (I.innerAssign a p z) (collector q) = I.innerSupply (collector q) ↔
      if I.kind q = .I then ((I.boundary q).map z).sum = 4 else
        ((I.boundary q).map (Angular.net ∘ a)).sum = -4 := by
  rw [innerNet,innerAssign,Network.collapse_div _ _ _ I.deleted_loops,I.aggregate_collector,
    I.div_collector]
  change _ = -(I.kind q).signed 4 ↔ _
  cases e : I.kind q with
  | I => simp [PathType.signed]
  | O =>
    have ho (c) (hc : c ∈ I.boundary q) : I.ty c = .O := by
      rw [ty,(I.on_face _ _).mp hc,e]
    obtain ⟨hz,hs⟩ := I.outer_sum a pad _ ho
    rw [hz,hs]
    simp [PathType.signed]
    omega

theorem inner_network_iff (a : C → Angular) {p z : C → ℤ} (pad : I.Padded p z) :
    I.innerNet.Feasible I.innerCap I.innerSupply (I.innerAssign a p z) ↔
      (∀ v, Angular.Balanced (I.corners v) a) ∧ (∀ q, I.InnerLocal (Angular.net ∘ a) p z q) := by
  rw [Network.Feasible,I.inner_bounds a pad,I.bounds_iff]
  constructor
  · rintro ⟨⟨valid,bits⟩,balance⟩
    constructor
    · intro v
      refine ⟨?_, ?_⟩
      · intro c hc
        have := valid c
        rwa [degree, (I.at_vertex _ _).mp hc] at this
      · rw [← I.inner_vertex a p z]
        exact balance _
    · intro q
      have sum := (I.inner_collector a pad q).mp (balance _)
      unfold InnerLocal
      split
      next hq =>
        refine ⟨?_,by rwa [ite_eq_left hq] at sum⟩
        intro c hc
        have eq := (I.on_face _ _).mp hc
        have h : I.ty c = .I := by rw [ty,eq,hq]
        refine ⟨(bits c).1, (bits c).2, ?_⟩
        rw [← eq]
        exact (I.inner_corner a p z ⟨c,h⟩).mp (balance _)
      next hq => rwa [ite_eq_right hq] at sum
  · rintro ⟨hv,hq⟩
    have cornerEq (c) (h : I.ty c = .I) :
        Bit (p c) ∧ Bit (z c) ∧
        (I.ty c).signed (a c).net + p c = p (I.next c) + z c := by
      have he := hq (I.face c)
      unfold ty at h
      rw [InnerLocal,ite_eq_left h] at he
      exact he.1 c ((I.on_face _ _).mpr rfl)
    refine ⟨⟨fun c => (hv (I.owner c)).1 c ((I.at_vertex _ _).mpr rfl),?_⟩,?_⟩
    · intro c
      cases ht : I.ty c with
      | I => exact ⟨(cornerEq c ht).1,(cornerEq c ht).2.1⟩
      | O => simp [Bit,(pad c ht).1,(pad c ht).2]
    · rintro (v | c | q)
      · change I.innerNet.div _ (vertex v) = _
        rw [I.inner_vertex]
        exact (hv v).2
      · exact (I.inner_corner a p z c).mpr (cornerEq _ c.property).2.2
      · apply (I.inner_collector a pad q).mpr
        have h := hq q
        unfold InnerLocal at h
        split at h
        next e => rw [ite_eq_left e]; exact h.2
        next e => rw [ite_eq_right e]; exact h

theorem inner_feasible_iff (a : D → Angular) :
    G.Feasible a false ↔ ∃ p z, I.Padded p z ∧
      I.innerNet.Feasible I.innerCap I.innerSupply (I.innerAssign (a ∘ I.name) p z) := by
  rw [I.inner_layout_iff]
  constructor
  · rintro ⟨hv,p,z,pad,hq⟩
    exact ⟨p,z,pad,(I.inner_network_iff _ pad).mpr ⟨hv,hq⟩⟩
  · rintro ⟨p,z,pad,h⟩
    obtain ⟨hv,hq⟩ := (I.inner_network_iff _ pad).mp h
    exact ⟨hv,p,z,pad,hq⟩

end ConvexOrthogonal.Layout.Index
