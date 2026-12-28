import ConvexOrthogonal.PlaneGraphs.IndexRows

/-!
§§3.2 and 6. Fill the next and previous arrays by zipping each
boundary with its one-step rotation. The abstract permutation
obtained from the partition is used only in the proof.
-/
namespace ConvexOrthogonal.Indexing
variable {C : Type} {m n : ℕ}

def links (l : List C) := l.zip (l.rotate 1)

theorem links_length (l : List C) : (links l).length = l.length := by
  simp [links]

theorem links_mem (l : List C) (σ : C → C)
    (step : ∀ i (hi : i < l.length), σ l[i] =
      if h : i+1 < l.length then l[i+1] else l[0]'(by omega)) (x y : C) :
    (x,y) ∈ links l ↔ x ∈ l ∧ σ x = y := by
  have at_i (i : ℕ) (h : i < (links l).length) :
      (links l)[i] = (l[i]'(by rwa [links_length] at h), σ (l[i]'(by rwa [links_length] at h))) := by
    simp only [links,List.getElem_zip,List.getElem_rotate,step]
    split
    next hi => simp [Nat.mod_eq_of_lt hi]
    next hi =>
      have : i+1 = l.length := by rw [links_length] at h; omega
      simp [this]
  constructor
  · intro hm
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hm
    rw [at_i] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨List.getElem_mem _,rfl⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    rw [← at_i i (by rwa [links_length])]
    exact List.getElem_mem _

def rotations (rs : Vector (List C) m) : List (C × C) :=
  (List.finRange m).flatMap (fun i => links rs[i])

def directions (rs : Vector (List (Fin n)) m) (pos : 0 < n) :=
  let edges := rotations rs
  (scatter ⟨0,pos⟩ edges,scatter ⟨0,pos⟩ (edges.map Prod.swap))

theorem directions_spec (rs : Vector (List (Fin n)) m) (pos : 0 < n)
    (face : Fin n → Fin m) (nd : ∀ q : Fin m, rs[q].Nodup)
    (mem : ∀ (c : Fin n) (q : Fin m), c ∈ rs[q] ↔ face c = q) :
    let a := directions rs pos
    (∀ x : Fin n, a.2[a.1[x]] = x) ∧ (∀ x : Fin n, a.1[a.2[x]] = x) ∧
    (∀ x, face a.1[x] = face x) ∧ ∀ (q : Fin m) i (hi : i < rs[q].length), a.1[rs[q][i]] =
      if h : i+1 < rs[q].length then rs[q][i+1] else rs[q][0]'(by omega) := by
  intro a
  obtain ⟨σ,same,step⟩ := cycle (fun q : Fin m => rs[q]) face nd mem
  have goes (x y) : (x,y) ∈ rotations rs ↔ σ x = y := by
    rw [rotations,List.mem_flatMap]
    constructor
    · rintro ⟨q,_,h⟩
      exact ((links_mem _ σ (step q) _ _).mp h).2
    · intro h
      exact ⟨face x,by simp,(links_mem _ σ (step _) _ _).mpr ⟨(mem _ _).mpr rfl,h⟩⟩
  have back (x y) : (x,y) ∈ (rotations rs).map Prod.swap ↔ σ.symm x = y := by
    change Prod.swap (y,x) ∈ (rotations rs).map Prod.swap ↔ _
    rw [List.mem_map_of_injective (show Function.Injective (Prod.swap (α := Fin n) (β := Fin n)) from fun p q h => by simpa using congrArg Prod.swap h)]
    rw [Equiv.symm_apply_eq,eq_comm (a:=x)]
    exact goes y x
  have f (x : Fin n) : a.1[x] = σ x :=
    read_scatter _ ((goes _ _).mpr rfl) (fun _ h => ((goes _ _).mp h).symm)
  have g (x : Fin n) : a.2[x] = σ.symm x :=
    read_scatter _ ((back _ _).mpr rfl) (fun _ h => ((back _ _).mp h).symm)
  exact ⟨fun x => by rw [g,f,Equiv.symm_apply_apply],
    fun x => by rw [f,g,Equiv.apply_symm_apply],
    fun x => by rw [f,same],fun q i h => by rw [f]; exact step q i h⟩

end ConvexOrthogonal.Indexing
