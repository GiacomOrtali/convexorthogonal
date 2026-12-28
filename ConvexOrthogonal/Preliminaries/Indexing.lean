module

public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.List.NodupEquivFin

/-! Index rows of a partition of a finite list, and cycle through each row. -/

@[expose] public section
namespace ConvexOrthogonal.Indexing

variable {D R : Type} {ds : List D}

/-- Every list of names in the ambient list has a list of positions. -/
theorem positions (l : List D) (mem : ∀ x ∈ l, x ∈ ds) :
    ∃ k : List (Fin ds.length), k.map ds.get = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem x (by simp))
    obtain ⟨k,eq⟩ := ih (fun y hy => mem y (by simp [hy]))
    exact ⟨i :: k, by rw [List.map_cons,eq]⟩

theorem rows (rs : List R) (row : R → List D)
    (unique : ds.Nodup) (perm : (rs.flatMap row).Perm ds) :
    ∃ (ls : Fin rs.length → List (Fin ds.length)) (owner : Fin ds.length → Fin rs.length),
      (∀ i, (ls i).map ds.get = row (rs.get i)) ∧ (∀ i, (ls i).Nodup) ∧
      ∀ c i, c ∈ ls i ↔ owner c = i := by
  have local_mem (i : Fin rs.length) (x) (hx : x ∈ row (rs.get i)) : x ∈ ds :=
    perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_, List.get_mem _ i, hx⟩)
  choose ls names using fun i => positions _ (local_mem i)
  have hnd := List.nodup_flatMap.mp (perm.nodup_iff.mpr unique)
  have inject := unique.injective_get
  have occurs (c : Fin ds.length) (i : Fin rs.length) :
      c ∈ ls i ↔ ds.get c ∈ row (rs.get i) := by
    rw [← names]
    exact (List.mem_map_of_injective inject).symm
  have exists_owner (c : Fin ds.length) : ∃ i, c ∈ ls i := by
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr (List.get_mem ds c))
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,(occurs c i).mpr hm⟩
  choose owner belongs using exists_owner
  refine ⟨ls,owner,names,fun i => ?_,fun c i => ?_⟩
  · apply List.Nodup.of_map ds.get
    rw [names]
    exact hnd.1 _ (List.get_mem _ i)
  · have disjoint := List.pairwise_iff_get.mp hnd.2
    constructor
    · intro h
      have hm := (occurs c i).mp h
      have ho := (occurs c _).mp (belongs c)
      rcases lt_trichotomy (owner c) i with hl | he | hl
      · exact False.elim (List.disjoint_left.mp (disjoint _ _ hl) ho hm)
      · exact he
      · exact False.elim (List.disjoint_left.mp (disjoint _ _ hl) hm ho)
    · rintro rfl
      exact belongs _

theorem cycle {C F : Type} [Finite C] (l : F → List C) (face : C → F)
    (nd : ∀ q, (l q).Nodup) (mem : ∀ c q, c ∈ l q ↔ face c = q) :
    ∃ σ : Equiv.Perm C, (∀ c, face (σ c) = face c) ∧
      ∀ q i (hi : i < (l q).length), σ (l q)[i] =
        if h : i+1 < (l q).length then (l q)[i+1] else (l q)[0]'(by omega) := by
  classical
  let step := fun c => (l (face c)).formPerm c
  have step_at (q i) (hi : i < (l q).length) :
      step (l q)[i] = (l q)[(i+1) % (l q).length]'(Nat.mod_lt _ (by omega)) := by
    unfold step
    rw [(mem _ _).mp (List.getElem_mem hi)]
    exact List.formPerm_apply_getElem _ (nd q) i hi
  have same (c) : face (step c) = face c := by
    have hc := (mem c (face c)).mpr rfl
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hc
    apply (mem _ _).mp
    have hs := step_at _ _ hi
    rw [he] at hs
    rw [hs]
    exact List.getElem_mem _
  have inj : Function.Injective step := by
    intro a b h
    have he := (same a).symm.trans ((congrArg face h).trans (same b))
    unfold step at h
    rw [he] at h
    exact (l (face b)).formPerm.injective h
  refine ⟨Equiv.ofBijective step ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    same,fun q i hi => ?_⟩
  change step _ = _
  rw [step_at]
  split
  next h => simp [Nat.mod_eq_of_lt h]
  next h =>
    have he : i+1 = (l q).length := by omega
    simp [he]

end ConvexOrthogonal.Indexing
