import ConvexOrthogonal.PlaneGraphs.IndexFace

/-!
# Exact correspondence between the incidence constraints and the multigraph

§3.2 `de:11`, §3.3 `le:12`. The hypotheses on I only identify entries of
the vertex and face lists. No balance or feasibility condition is assumed.
-/

namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D V C F : Type*} {G : Layout D} (I : G.Index V C F)

theorem layout_iff (a : D → Angular) :
    G.Feasible a ↔ (∀ v, Angular.Balanced (I.corners v) (a ∘ I.name)) ∧
      ∃ p z, ∀ q, I.Local (Angular.net ∘ (a ∘ I.name)) p z q := by
  rw [← I.global_iff]
  have vx (v) : Angular.Balanced ((I.corners v).map I.name) a ↔
      Angular.Balanced (I.corners v) (a ∘ I.name) := by
    simp [Angular.Balanced, List.map_map, Function.comp_def]
  have fx (q) :
      FaceArcs.Balance (I.kind q) (((I.boundary q).map I.name).map (Angular.net ∘ a)) true ↔
      FaceArcs.Cycle (I.kind q) ((I.boundary q).map (Angular.net ∘ (a ∘ I.name))) := by
    cases I.kind q <;> simp [FaceArcs.Balance, PathType.tested, List.map_map, Function.comp_def]
  constructor
  · intro h
    exact ⟨fun v => (vx v).mp (h.1 _ ((I.vertex_lists _).mpr ⟨v,rfl⟩)),
      fun q => (fx q).mp (h.2 _ ((I.face_lists _).mpr ⟨q,rfl⟩))⟩
  · rintro ⟨hv,hq⟩
    constructor
    · intro l hl
      obtain ⟨v,rfl⟩ := (I.vertex_lists _).mp hl
      exact (vx v).mpr (hv v)
    · intro l hl
      obtain ⟨q,rfl⟩ := (I.face_lists _).mp hl
      exact (fx q).mpr (hq q)

theorem bounds_iff (a : C → Angular) (p z : C → ℤ) :
    Bounds I.cap (assign a p z) ↔
      (∀ c, Angular.Valid (I.degree c) (a c)) ∧ (∀ c, Bit (p c) ∧ Bit (z c)) := by
  constructor
  · intro h
    constructor
    · intro c
      have hrev : 0 ≤ (a c).reverse ∧ (a c).reverse ≤ (if I.degree c = 2 then 1 else 0) :=
        h (.inr (.inl c))
      refine ⟨h (.inl c), ⟨hrev.1, ?_⟩, ?_⟩
      · split at hrev <;> omega
      · intro hd
        rw [ite_eq_right hd] at hrev
        omega
    · exact fun c => ⟨h (.inr (.inr (.inl c))), h (.inr (.inr (.inr c)))⟩
  · rintro ⟨h, bits⟩ e
    rcases e with c | c | c | c
    · exact (h c).1
    · change 0 ≤ (a c).reverse ∧ (a c).reverse ≤ (if I.degree c = 2 then 1 else 0)
      split
      · exact (h c).2.1
      next hd => rw [(h c).2.2 hd]; exact ⟨le_rfl, le_rfl⟩
    · exact (bits c).1
    · exact (bits c).2

variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]

private theorem bal_corner (a : C → Angular) (p z : C → ℤ) (c : C) :
    I.net.div (assign a p z) (corner c) = I.supply (corner c) ↔
    (I.ty c).signed (a c).net + p c = p (I.next c) + z c := by
  rw [I.div_corner]
  change _ = 0 ↔ _
  cases I.ty c <;> simp [PathType.signed] <;> omega

private theorem bal_collector (a : C → Angular) (p z : C → ℤ) (q : F) :
    I.net.div (assign a p z) (collector q) = I.supply (collector q) ↔
    ((I.boundary q).map z).sum = 4 := by
  rw [I.div_collector]
  change _ = -(I.kind q).signed 4 ↔ _
  cases I.kind q <;> simp [PathType.signed]

theorem network_iff (a : C → Angular) (p z : C → ℤ) :
    I.net.Feasible I.cap I.supply (assign a p z) ↔
      (∀ v, Angular.Balanced (I.corners v) a) ∧ (∀ q, I.Local (Angular.net ∘ a) p z q) := by
  rw [Network.Feasible, I.bounds_iff]
  constructor
  · rintro ⟨⟨valid,bits⟩,balance⟩
    constructor
    · intro v
      refine ⟨?_, ?_⟩
      · intro c hc
        have := valid c
        rwa [degree, (I.at_vertex _ _).mp hc] at this
      · rw [← I.div_vertex a p z]
        exact balance _
    · intro q
      refine ⟨?_, (I.bal_collector a p z q).mp (balance _)⟩
      intro c hc
      refine ⟨(bits c).1, (bits c).2, ?_⟩
      rw [← (I.on_face _ _).mp hc]
      exact (I.bal_corner a p z c).mp (balance _)
  · rintro ⟨hv,hq⟩
    have cornerEq (c) := (hq (I.face c)).1 c ((I.on_face _ _).mpr rfl)
    refine ⟨⟨fun c => (hv (I.owner c)).1 c ((I.at_vertex _ _).mpr rfl),
      fun c => ⟨(cornerEq c).1, (cornerEq c).2.1⟩⟩, ?_⟩
    intro x
    rcases x with v | c | q
    · change I.net.div (assign a p z) (vertex v) = _
      rw [I.div_vertex]
      exact (hv v).2
    · exact (I.bal_corner a p z c).mpr (cornerEq c).2.2
    · exact (I.bal_collector a p z q).mpr (hq q).2

/-- Every fixed angular assignment has exactly the same feasibility
test in either formulation. -/
theorem feasible_iff (a : D → Angular) :
    G.Feasible a ↔ ∃ p z, I.net.Feasible I.cap I.supply (assign (a ∘ I.name) p z) := by
  rw [I.layout_iff]
  constructor
  · rintro ⟨hv,p,z,hq⟩
    exact ⟨p,z,(I.network_iff _ _ _).mpr ⟨hv,hq⟩⟩
  · rintro ⟨p,z,h⟩
    obtain ⟨hv,hq⟩ := (I.network_iff _ _ _).mp h
    exact ⟨hv,p,z,hq⟩

omit [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C] in
/-- Any assignment on the four families has a projection on the ambient
dart type. Values outside the finite corner set can be set to zero. -/
theorem project (g : Arc C → ℤ) :
    ∃ a : D → Angular, ∃ p z, g = assign (a ∘ I.name) p z := by
  classical
  let w := fun c => Angular.mk (g (.inl c)) (g (.inr (.inl c)))
  let a := Function.extend I.name w (fun _ => ⟨0,0⟩)
  have he : a ∘ I.name = w := by
    funext c
    exact I.unique.extend_apply w (fun _ => ⟨0,0⟩) c
  refine ⟨a, fun c => g (.inr (.inr (.inl c))), fun c => g (.inr (.inr (.inr c))), ?_⟩
  rw [he]
  funext e
  rcases e with c | c | c | c <;> rfl

/-- Equality of attainable integral costs, expressed using the real
objective of the generic directed network. -/
theorem attainable_iff (k : ℝ) :
    (∃ g, I.net.Feasible I.cap I.supply g ∧ I.net.value (lift g) = k) ↔
    (∃ a, G.Feasible a ∧ (G.cost a : ℝ) = k) := by
  constructor
  · rintro ⟨g,hg,val⟩
    obtain ⟨a,p,z,rfl⟩ := I.project g
    rw [I.value] at val
    exact ⟨a,(I.feasible_iff a).mpr ⟨p,z,hg⟩,val⟩
  · rintro ⟨a,ha,val⟩
    obtain ⟨p,z,hg⟩ := (I.feasible_iff a).mp ha
    exact ⟨_,hg,(I.value a p z).trans val⟩

theorem project_optimal {g : Arc C → ℤ} (h : I.net.Optimal I.cap I.supply g) :
    ∃ a, G.Feasible a ∧ I.net.value (lift g) = (G.cost a : ℝ) ∧
      ∀ a', G.Feasible a' → G.cost a ≤ G.cost a' := by
  obtain ⟨a,p,z,rfl⟩ := I.project g
  refine ⟨a,(I.feasible_iff a).mpr ⟨p,z,h.1⟩,I.value _ _ _,?_⟩
  intro a' h'
  obtain ⟨p',z',hg'⟩ := (I.feasible_iff a').mp h'
  have le := h.2 _ hg'.real
  rw [I.value, I.value] at le
  exact_mod_cast le

omit [DecidableEq V] [DecidableEq F] [Fintype C] in
theorem nonnegative_cost (e : Arc C) : 0 ≤ I.net.cost e := by
  rcases e with c | c | c | c
  · exact le_rfl
  · change (0 : ℝ) ≤ if c ∈ I.paid then 1 else 0
    split <;> simp
  · exact le_rfl
  · exact le_rfl

omit [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C] in
theorem nonnegative_capacity (e : Arc C) : 0 ≤ I.cap e := by
  rcases e with c | c | c | c
  · exact zero_le_one
  · change (0 : ℤ) ≤ if I.degree c = 2 then 1 else 0
    split <;> simp
  · exact zero_le_one
  · exact zero_le_one

end ConvexOrthogonal.Layout.Index
