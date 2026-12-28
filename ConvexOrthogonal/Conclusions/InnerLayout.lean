import ConvexOrthogonal.Conclusions.InnerNetwork

/-!
# Local constraints for internal convexity (§6)

The absent outer arcs can be padded by zero when a common index
type is convenient. They impose no equations at outer corners.
-/
namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

def InnerLocal (ρ p z : C → ℤ) (q : F) :=
  if I.kind q = .I then I.Local ρ p z q else ((I.boundary q).map ρ).sum = -4

def Padded (p z : C → ℤ) := ∀ c, I.ty c = .O → p c = 0 ∧ z c = 0

theorem inner_global_iff (ρ : C → ℤ) :
    (∀ q, FaceArcs.Balance (I.kind q) ((I.boundary q).map ρ) false) ↔
      ∃ p z, I.Padded p z ∧ ∀ q, I.InnerLocal ρ p z q := by
  have local_eq (q) : FaceArcs.Balance (I.kind q) ((I.boundary q).map ρ) false ↔
      ∃ p z, (I.kind q = .O → ∀ c, p c = 0 ∧ z c = 0) ∧ I.InnerLocal ρ p z q := by
    by_cases h : I.kind q = .I
    · have eq : FaceArcs.Balance (I.kind q) ((I.boundary q).map ρ) false ↔
          FaceArcs.Cycle (I.kind q) ((I.boundary q).map ρ) := by
        simp [h, FaceArcs.Balance,PathType.tested]
      rw [eq]
      simp only [InnerLocal,h,ite_true]
      constructor
      · intro hc
        rw [← h] at hc
        obtain ⟨p,z,hl⟩ := I.to_local q ρ hc
        exact ⟨p,z,by simp,hl⟩
      · rintro ⟨p,z,_,hl⟩
        rw [← h]
        exact I.of_local q ρ p z hl
    · have ho : I.kind q = .O := by cases he : I.kind q <;> simp_all
      simp only [ho,FaceArcs.Balance,PathType.tested,InnerLocal]
      constructor
      · intro hs
        exact ⟨fun _ => 0,fun _ => 0,fun _ _ => ⟨rfl,rfl⟩,hs⟩
      · rintro ⟨_,_,_,hs⟩
        exact hs
  constructor
  · intro test
    choose p z spec using fun q => (local_eq q).mp (test q)
    refine ⟨fun c => p (I.face c) c,fun c => z (I.face c) c,
      fun c h => (spec (I.face c)).1 h c,?_⟩
    intro q
    have h := (spec q).2
    unfold InnerLocal at h ⊢
    split at h
    next hq =>
      rw [ite_eq_left hq]
      constructor
      · intro c hc
        simp only [I.same_face, (I.on_face c q).mp hc]
        exact h.1 c hc
      · have eq : (I.boundary q).map (fun c => z (I.face c) c) = (I.boundary q).map (z q) :=
          List.map_congr_left (fun c hc => by rw [(I.on_face c q).mp hc])
        rw [eq]
        exact h.2
    next hq => rw [ite_eq_right hq]; exact h
  · rintro ⟨p,z,_,all⟩ q
    have h := all q
    unfold InnerLocal at h
    split at h
    next hq => exact (local_eq q).mpr ⟨p,z,by simp [hq],by rwa [InnerLocal,ite_eq_left hq]⟩
    next hq =>
      exact (local_eq q).mpr ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨rfl,rfl⟩,
        by rwa [InnerLocal,ite_eq_right hq]⟩

theorem inner_layout_iff (a : D → Angular) :
    G.Feasible a false ↔ (∀ v, Angular.Balanced (I.corners v) (a ∘ I.name)) ∧
      ∃ p z, I.Padded p z ∧ ∀ q, I.InnerLocal (Angular.net ∘ (a ∘ I.name)) p z q := by
  rw [← I.inner_global_iff]
  have vx (v) : Angular.Balanced ((I.corners v).map I.name) a ↔
      Angular.Balanced (I.corners v) (a ∘ I.name) := by
    simp [Angular.Balanced,List.map_map,Function.comp_def]
  have fx (q) :
      FaceArcs.Balance (I.kind q) (((I.boundary q).map I.name).map (Angular.net ∘ a)) false ↔
      FaceArcs.Balance (I.kind q) ((I.boundary q).map (Angular.net ∘ (a ∘ I.name))) false := by
    simp [List.map_map,Function.comp_def]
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

end ConvexOrthogonal.Layout.Index
