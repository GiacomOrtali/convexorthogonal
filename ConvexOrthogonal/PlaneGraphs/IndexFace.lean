import ConvexOrthogonal.PlaneGraphs.IncidenceNet

/-! §3.2. Converting the cyclic array indices of de:11 to corner identifiers. -/

namespace ConvexOrthogonal.Layout.Index
variable {D V C F : Type*} {G : Layout D} (I : G.Index V C F)

def Local (ρ p z : C → ℤ) (q : F) :=
  (∀ c ∈ I.boundary q, Bit (p c) ∧ Bit (z c) ∧
    (I.kind q).signed (ρ c) + p c = p (I.next c) + z c) ∧
  ((I.boundary q).map z).sum = 4

private theorem radial_eq {l : List C} {z : ℕ → ℤ} {Z : C → ℤ}
    (h : ∀ i (hi : i < l.length), z i = Z l[i]) :
    FaceArcs.radial l.length z = (l.map Z).sum := by
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_map]
  exact h _ _

theorem to_local (q : F) (ρ : C → ℤ)
    (h : FaceArcs.Cycle (I.kind q) ((I.boundary q).map ρ)) :
    ∃ p z, I.Local ρ p z q := by
  classical
  obtain ⟨p,z,⟨h0,step⟩,close,rad⟩ := h
  rw [List.length_map] at close rad
  let l := I.boundary q
  let P := fun c => p (l.idxOf c)
  let Z := fun c => z (l.idxOf c)
  have idx (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := (I.f_unique q).idxOf_getElem i hi
  refine ⟨P, Z, ?_, ?_⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_, hz, eq⟩ := step i (by simpa using hi)
    rw [List.getElem_map] at eq
    have bit : Bit (p i) := by
      cases i with
      | zero => exact h0
      | succ i => exact (step i (by rw [List.length_map]; omega)).1
    have next : P (I.next (I.boundary q)[i]) = p (i+1) := by
      rw [I.order]
      split
      next hj => exact congrArg p (idx _ hj)
      next hj =>
        have he : i+1 = (I.boundary q).length := by omega
        exact (congrArg p (idx 0 (by unfold l; omega))).trans (by rw [he, close])
    rw [next]
    unfold P Z
    rw [idx i hi]
    exact ⟨bit, hz, eq⟩
  · rw [← radial_eq (z := z) (fun i hi => (congrArg z (idx i hi)).symm)]
    exact rad

private def read (l : List C) (P : C → ℤ) (i : ℕ) : ℤ :=
  if h : i < l.length then P l[i] else if h0 : 0 < l.length then P l[0] else 0

private theorem read_at (l : List C) (P : C → ℤ) (i : ℕ) (hi : i < l.length) :
    read l P i = P l[i] := by simp [read, hi]

theorem of_local (q : F) (ρ p z : C → ℤ) (h : I.Local ρ p z q) :
    FaceArcs.Cycle (I.kind q) ((I.boundary q).map ρ) := by
  let l := I.boundary q
  refine ⟨read l p, read l z, ⟨?_, ?_⟩, ?_, ?_⟩
  · by_cases h0 : 0 < l.length
    · rw [read_at l p 0 h0]
      exact (h.1 _ (List.getElem_mem h0)).1
    · simp [read, h0, Bit]
  · intro i hi
    rw [List.length_map] at hi
    obtain ⟨hb, hz, eq⟩ := h.1 _ (List.getElem_mem hi)
    have next : read l p (i+1) = p (I.next l[i]) := by
      unfold l
      rw [I.order]
      split
      next hj => exact read_at _ _ _ hj
      next hj => simp [read, hj, show 0 < (I.boundary q).length by omega]
    have mem : I.next l[i] ∈ I.boundary q :=
      (I.on_face _ _).mpr ((I.same_face _).trans ((I.on_face _ _).mp (List.getElem_mem hi)))
    rw [next, read_at l z i hi, read_at l p i hi, List.getElem_map]
    exact ⟨(h.1 _ mem).1, hz, eq⟩
  · rw [List.length_map]
    change read l p 0 = read l p l.length
    by_cases h0 : 0 < l.length <;> simp [read, h0]
  · rw [List.length_map, radial_eq (read_at l z)]
    exact h.2

/-- Local choices on different faces form one assignment because the
corner identifiers partition by face. -/
theorem global_iff (ρ : C → ℤ) :
    (∀ q, FaceArcs.Cycle (I.kind q) ((I.boundary q).map ρ)) ↔
      ∃ p z, ∀ q, I.Local ρ p z q := by
  constructor
  · intro all
    choose p z spec using fun q => I.to_local q ρ (all q)
    refine ⟨fun c => p (I.face c) c, fun c => z (I.face c) c, ?_⟩
    intro q
    constructor
    · intro c hc
      simp only [I.same_face, (I.on_face c q).mp hc]
      exact (spec q).1 c hc
    · have eq : (I.boundary q).map (fun c => z (I.face c) c) = (I.boundary q).map (z q) :=
        List.map_congr_left (fun c hc => by rw [(I.on_face c q).mp hc])
      rw [eq]
      exact (spec q).2
  · rintro ⟨p,z,all⟩ q
    exact I.of_local q ρ p z (all q)

end ConvexOrthogonal.Layout.Index
