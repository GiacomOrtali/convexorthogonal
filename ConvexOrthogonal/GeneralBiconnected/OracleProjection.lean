import ConvexOrthogonal.GeneralBiconnected.OracleBalance
import ConvexOrthogonal.GeneralBiconnected.OracleVertex

/-! §5.3, sec:oracle-correctness. The incidence representation and the
directed multigraph have exactly the same attainable costs, after the
one preliminary rejection check for masked fixed letters. -/
namespace ConvexOrthogonal.Common.Choice.Index
open Flow
variable {D V C F : Type} {G : Choice D} (I : G.Index V C F)

theorem rows_iff (f : D → Angular) :
    (∀ a ∈ G.rows, a.1.equations (a.2.map (inflow G.p f)) ∧
      (a.1.mask → ∀ x ∈ a.2, angle f x = ⟨0,0⟩)) ↔
    (∀ q, (I.rule q).equations ((I.boundary q).map (I.rotation (angle f ∘ I.slot)))) ∧
      (∀ c, (I.rule (I.face c)).mask → angle f (I.slot c) = ⟨0,0⟩) := by
  have eq (q) : ((I.boundary q).map I.slot).map (inflow G.p f) =
      (I.boundary q).map (I.rotation (angle f ∘ I.slot)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun c _ => inflow_eq G.p f (I.slot c))
  constructor
  · intro rows
    constructor
    · intro q
      rw [← eq]
      exact (rows _ ((I.face_lists _).mpr ⟨q,rfl⟩)).1
    · intro c hm
      exact (rows _ ((I.face_lists _).mpr ⟨I.face c,rfl⟩)).2 hm _
        (List.mem_map_of_mem ((I.on_face _ _).mpr rfl))
  · rintro ⟨row,off⟩ a ha
    obtain ⟨q,rfl⟩ := (I.face_lists _).mp ha
    refine ⟨?_,?_⟩
    · exact (eq q).symm ▸ row q
    · intro hm x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact off c (by rw [(I.on_face _ _).mp hc]; exact hm)

variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]

theorem feasible_iff (hg : G.Indexed) (f : D → Angular) :
    G.Feasible f ↔ G.Clean ∧
      (∀ d ∈ G.vertices.flatten, (G.p d).corner = none → f d = ⟨0,0⟩) ∧
      ∃ p z, I.net.Feasible I.cap I.supply (assign (angle f ∘ I.slot) p z) := by
  rw [split_feasible,I.vertex_iff,I.rows_iff,I.global_iff _ hg]
  constructor
  · rintro ⟨clean,⟨arc,bal,off⟩,⟨p,z,loc⟩,mask⟩
    exact ⟨clean,off,p,z,(I.network_iff _ _ _).mpr ⟨⟨arc,mask⟩,bal,loc⟩⟩
  · rintro ⟨clean,off,p,z,flow⟩
    obtain ⟨⟨arc,mask⟩,bal,loc⟩ := (I.network_iff _ _ _).mp flow
    exact ⟨clean,⟨arc,bal,off⟩,⟨p,z,loc⟩,mask⟩

theorem project_flow {g : Arc C → Int} (hg : G.Indexed) (hc : G.Clean)
    (h : I.net.Feasible I.cap I.supply g) :
    ∃ f, G.Feasible f ∧ I.net.value (lift g) + (G.offset : ℝ) = (G.cost f : ℝ) := by
  let a := fun c => Angular.mk (g (.inl c)) (g (.inr (.inl c)))
  let p := fun c => g (.inr (.inr (.inl c)))
  let z := fun c => g (.inr (.inr (.inr c)))
  have eq : g = assign a p z := by
    funext e
    rcases e with c | c | c | c <;> rfl
  rw [eq] at h ⊢
  obtain ⟨f,off,ea⟩ := I.project a (I.fixed_zero ((I.network_iff _ _ _).mp h).1)
  rw [ea] at h ⊢
  exact ⟨f,(I.feasible_iff hg f).mpr ⟨hc,off,p,z,h⟩,by rw [I.value,sub_add_cancel]⟩

theorem attainable_iff (hg : G.Indexed) (hc : G.Clean) (k : ℝ) :
    (∃ g, I.net.Feasible I.cap I.supply g ∧ I.net.value (lift g) + (G.offset : ℝ) = k) ↔
      (∃ f, G.Feasible f ∧ (G.cost f : ℝ) = k) := by
  constructor
  · rintro ⟨g,flow,rfl⟩
    obtain ⟨f,h,e⟩ := I.project_flow hg hc flow
    exact ⟨f,h,e.symm⟩
  · rintro ⟨f,h,rfl⟩
    obtain ⟨_,_,p,z,flow⟩ := (I.feasible_iff hg f).mp h
    exact ⟨_,flow,by rw [I.value,sub_add_cancel]⟩

theorem project_optimal {g : Arc C → Int} (hg : G.Indexed) (hc : G.Clean)
    (h : I.net.Optimal I.cap I.supply g) :
    ∃ f, G.Feasible f ∧ I.net.value (lift g) + (G.offset : ℝ) = (G.cost f : ℝ) ∧
      ∀ a, G.Feasible a → G.cost f ≤ G.cost a := by
  obtain ⟨f,hf,eq⟩ := I.project_flow hg hc h.1
  refine ⟨f,hf,eq,fun a ha => ?_⟩
  obtain ⟨g',hg',e⟩ := (I.attainable_iff hg hc _).mpr ⟨a,ha,rfl⟩
  have le : (G.cost f : ℝ) ≤ (G.cost a : ℝ) := by
    rw [← eq,← e]
    exact add_le_add_left (h.2 _ hg'.real) _
  exact_mod_cast le

end ConvexOrthogonal.Common.Choice.Index
