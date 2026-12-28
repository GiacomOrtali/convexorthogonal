import ConvexOrthogonal.GeneralBiconnected.MessageBounds

/-! §5.5 le:all-R-outputs. Enumerate at most three additional
children directly. Avoid traversing an exponential powerset and
filtering it afterwards. The empty set occurs exactly once. -/
namespace ConvexOrthogonal.MessageBounds
variable {E : Type} [DecidableEq E]

def upTo : Nat → List E → List (Finset E)
  | 0,_ => [∅]
  | _+1,[] => [∅]
  | k+1,x :: xs => (upTo k xs).map (insert x) ++ upTo (k+1) xs

theorem mem_upTo (k : Nat) (xs : List E) (s : Finset E) :
    s ∈ upTo k xs ↔ s ⊆ xs.toFinset ∧ s.card ≤ k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp [upTo]; rintro rfl; simp
  | cons x xs ih =>
    cases k with
    | zero => simp [upTo]; rintro rfl; simp
    | succ k =>
      rw [upTo,List.mem_append,List.mem_map,ih,List.toFinset_cons]
      constructor
      · rintro (⟨t,ht,rfl⟩|⟨ht,le⟩)
        · obtain ⟨sub,le⟩ := (ih _ _).mp ht
          exact ⟨Finset.insert_subset_insert x sub,
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ le)⟩
        · exact ⟨ht.trans (Finset.subset_insert _ _),le⟩
      · rintro ⟨sub,le⟩
        by_cases hx : x ∈ s
        · have hs : s.erase x ⊆ xs.toFinset := by
            intro a ha
            obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
            exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
          exact .inl ⟨s.erase x,(ih _ _).mpr ⟨hs,by
            rw [Finset.card_erase_of_mem hx]; omega⟩,Finset.insert_erase hx⟩
        · exact .inr ⟨fun a ha => (Finset.mem_insert.mp (sub ha)).resolve_left
            (fun e => hx (e ▸ ha)),le⟩

theorem nodup_upTo (k : Nat) {xs : List E} (h : xs.Nodup) : (upTo k xs).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [upTo]
  | cons x xs ih =>
    cases k with
    | zero => simp [upTo]
    | succ k =>
      obtain ⟨hx,nd⟩ := List.nodup_cons.mp h
      have out {m : Nat} {s : Finset E} (hs : s ∈ upTo m xs) : x ∉ s :=
        fun e => hx (List.mem_toFinset.mp (((mem_upTo ..).mp hs).1 e))
      rw [upTo,List.nodup_append]
      refine ⟨?_,ih _ nd,?_⟩
      · apply (ih k nd).map_on
        intro s hs t ht eq
        have := congrArg (fun w : Finset E => w.erase x) eq
        simpa [out hs,out ht] using this
      · intro s hs t ht e
        subst t
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
        exact out ht (Finset.mem_insert_self _ _)

theorem choices_list (xs : List E) : (upTo 3 xs).toFinset = choices xs.toFinset := by
  ext s
  rw [List.mem_toFinset,mem_upTo,choices,Finset.mem_filter,Finset.mem_powerset]

theorem choices_length {xs : List E} (h : xs.Nodup) :
    (upTo 3 xs).length = (choices xs.toFinset).card := by
  rw [← choices_list,List.toFinset_card_of_nodup (nodup_upTo _ h)]

end ConvexOrthogonal.MessageBounds
