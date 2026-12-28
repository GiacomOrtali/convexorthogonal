import ConvexOrthogonal.GeneralBiconnected.OracleHidden

/-! §5.3, the finite consistency check for the catalogue. At one
ordinary skeleton vertex, reserve one quarter-turn unit for each
unassigned sector. If there is a surplus it can be put into any
unassigned sector. Rows in the vertex partition can be extended
independently. -/

namespace ConvexOrthogonal.Oracle.Angles
variable {E : Type} {ds : List (Dart E)} {f : Dart E → Option Nat} {g : Dart E → Nat}
  {l r : Side E} {vs : List (List (Dart E))}

def Extends (f : Dart E → Option Nat) (g : Dart E → Nat) :=
  ∀ d n, f d = some n → g d = n

def CompatibleRow (ds : List (Dart E)) (g : Dart E → Nat) :=
  (∀ n ∈ ds.map g, 0 < n) ∧ (ds.map g).sum = 4

def reserve (f : Dart E → Option Nat) (d : Dart E) := (f d).getD 1

def Room (f : Dart E → Option Nat) (ds : List (Dart E)) : Prop :=
  (∀ n ∈ ds.map (reserve f), 0 < n) ∧ (ds.map (reserve f)).sum ≤ 4 ∧
  ((ds.map (reserve f)).sum < 4 → ∃ d ∈ ds, f d = none)

instance (f : Dart E → Option Nat) (ds : List (Dart E)) : Decidable (Room f ds) := by
  unfold Room
  infer_instance

theorem Extends.reserve_eq (h : Extends f g) {d} (hf : f d ≠ none) :
    reserve f d = g d := by
  cases e : f d with
  | none => contradiction
  | some n => rw [reserve,e,h _ _ e]; rfl

theorem CompatibleRow.room (h : CompatibleRow ds g) (ext : Extends f g) : Room f ds := by
  have one (d) (hd : d ∈ ds) : 0 < reserve f d ∧ reserve f d ≤ g d := by
    have pos := h.1 _ (List.mem_map_of_mem hd)
    by_cases e : f d = none
    · simp [reserve,e]; exact pos
    rw [ext.reserve_eq e]
    exact ⟨pos,Nat.le_refl _⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
    exact (one _ hd).1
  · rw [← h.2]
    clear h
    induction ds with
    | nil => exact Nat.le_refl _
    | cons d ds ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (one _ List.mem_cons_self).2
        (ih fun _ hd => one _ (List.mem_cons_of_mem _ hd))
  · intro lt
    by_contra no
    have eq : ds.map (reserve f) = ds.map g := List.map_congr_left
      (fun d hd => ext.reserve_eq (fun e => no ⟨d,hd,e⟩))
    rw [eq,h.2] at lt
    contradiction

private theorem reserve_ext (f : Dart E → Option Nat) : Extends f (reserve f) := by
  intro d n e
  rw [reserve,e]
  rfl

theorem Room.extend (h : Room f ds) (nd : ds.Nodup) :
    ∃ g, Extends f g ∧ CompatibleRow ds g := by
  classical
  by_cases eq : (ds.map (reserve f)).sum = 4
  · exact ⟨_,reserve_ext f,h.1,eq⟩
  have lt := Nat.lt_of_le_of_ne h.2.1 eq
  obtain ⟨d,hd,free⟩ := h.2.2 lt
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hd
  let spare := 4 - ((a ++ d :: b).map (reserve f)).sum
  let g x := if x = d then reserve f x + spare else reserve f x
  have same {xs : List (Dart E)} (out : d ∉ xs) : xs.map g = xs.map (reserve f) :=
    List.map_congr_left fun x hx => ite_eq_right (fun e : x = d => out (e ▸ hx))
  refine ⟨g,?_,?_,?_⟩
  · intro x n e
    have ne : x ≠ d := by rintro rfl; rw [free] at e; contradiction
    unfold g
    rw [ite_eq_right ne]
    exact reserve_ext f x n e
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    have pos := h.1 _ (List.mem_map_of_mem hx)
    unfold g
    split <;> omega
  · obtain ⟨_,tail,sep⟩ := List.nodup_append.mp nd
    have ha : d ∉ a := fun m => sep _ m _ List.mem_cons_self rfl
    have hb := (List.nodup_cons.mp tail).1
    rw [List.map_append,List.map_cons,same ha,same hb,List.sum_append,List.sum_cons]
    have gd : g d = reserve f d + spare := ite_eq_left rfl
    rw [gd]
    unfold spare
    rw [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at lt ⊢
    omega

def RowsFit (vs : List (List (Dart E))) (l r : Side E) (f : Dart E → Option Nat) :=
  ∀ ds ∈ vs, Ordinary l r ds → Room f ds

instance [DecidableEq E] (vs : List (List (Dart E))) (l r : Side E)
    (f : Dart E → Option Nat) : Decidable (RowsFit vs l r f) := by
  unfold RowsFit Ordinary
  infer_instance

theorem RowsFit.extend (h : RowsFit vs l r f) (nd : vs.flatten.Nodup) :
    ∃ g, Extends f g ∧ ∀ ds ∈ vs, Ordinary l r ds → CompatibleRow ds g := by
  classical
  induction vs with
  | nil => exact ⟨_,reserve_ext _,by simp⟩
  | cons ds vs ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨head,tail,dis⟩ := List.nodup_append.mp nd
    obtain ⟨z,ez,hz⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) tail
    by_cases ordinary : Ordinary l r ds
    · obtain ⟨w,ew,hw⟩ := (h _ List.mem_cons_self ordinary).extend head
      let g d := if d ∈ ds then w d else z d
      refine ⟨g,?_,?_⟩
      · intro d n e
        unfold g
        split
        · exact ew _ _ e
        · exact ez _ _ e
      · intro xs m ok
        rcases List.mem_cons.mp m with rfl | m
        · have e : xs.map g = xs.map w := List.map_congr_left fun _ hx => ite_eq_left hx
          rw [CompatibleRow,e]; exact hw
        · have e : xs.map g = xs.map z := List.map_congr_left fun x hx =>
            ite_eq_right (fun hd => dis x hd x (List.mem_flatten.mpr ⟨xs,m,hx⟩) rfl)
          rw [CompatibleRow,e]; exact hz _ m ok
    · refine ⟨z,ez,?_⟩
      intro xs m ok
      rcases List.mem_cons.mp m with rfl | m
      · exact (ordinary ok).elim
      exact hz _ m ok

end ConvexOrthogonal.Oracle.Angles
