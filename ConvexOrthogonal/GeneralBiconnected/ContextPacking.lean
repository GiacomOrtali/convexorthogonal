import ConvexOrthogonal.GeneralBiconnected.ContextFactors

/-! §4 le:21(b). Recover one complete cyclic order at each vertex
or face from its carried factors. Each label occurs exactly once in
the resulting lists. No designated start of a cyclic row is needed. -/
namespace ConvexOrthogonal.Oracle.Seam.Packing
variable {E K : Type} {rows : List (List (Dart E))} {labels : List K}
  {f : K → List (Dart E)} (p : Packing rows labels f)
include p

private theorem finish {a : List (Dart E)} (ma : a ∈ rows) (u : List K)
    (used : u.flatMap f ≠ []) (rest : List (Dart E))
    (eq : a.IsRotated (u.flatMap f ++ rest)) :
    ∃ ys : List K, rest = ys.flatMap f := by
  cases rest with
  | nil => exact ⟨[],rfl⟩
  | cons d r =>
    have nd := eq.perm.nodup (p.row_nodup ma)
    have touch : d ∈ a := eq.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨i,hi⟩ := p.progress ma touch
    have part := p.at_row ma touch hi
    have inside : f i ⊆ d :: r := by
      intro x hx
      rcases List.mem_append.mp (eq.mem_iff.mp (part.subset hx)) with h | h
      · obtain ⟨j,hj,db⟩ := List.mem_flatMap.mp h
        obtain rfl := p.owner db hx
        have both := List.mem_flatMap.mpr ⟨_,hj,hi⟩
        exact ((List.nodup_append.mp nd).2.2 d both d List.mem_cons_self rfl).elim
      exact h
    obtain ⟨z,packed⟩ := start_of_factor part
    obtain ⟨xs,spl⟩ := prefix_after nd used hi inside (eq.symm.trans packed)
    have short : xs.length < (d :: r).length := by
      rw [← spl,List.length_append]
      exact Nat.lt_add_of_pos_left (List.length_pos_of_mem hi)
    have next : a.IsRotated ((u ++ [i]).flatMap f ++ xs) := by
      rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.append_assoc,spl]
      exact eq
    have more : (u ++ [i]).flatMap f ≠ [] :=
      List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨i,by simp,hi⟩)
    obtain ⟨tail,g⟩ := finish ma (u ++ [i]) more xs next
    exact ⟨i :: tail,by rw [List.flatMap_cons,← g,spl]⟩
termination_by rest.length

theorem row {a} (ma : a ∈ rows) : ∃ xs : List K, a.IsRotated (xs.flatMap f) := by
  by_cases ne : a = []
  · subst a; exact ⟨[],.refl _⟩
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨i,hi⟩ := p.progress ma hd
  obtain ⟨xs,cy⟩ := start_of_factor (p.at_row ma hd hi)
  have e : [i].flatMap f = f i := by simp
  obtain ⟨rest,h⟩ := p.finish ma [i] (by rw [e]; exact p.present _) xs (by rw [e]; exact cy)
  exact ⟨i :: rest,by rw [List.flatMap_cons,← h]; exact cy⟩

private theorem collect (rs : List (List (Dart E))) (sub : rs ⊆ rows) :
    ∃ ws : List (List K), SameRows rs (ws.map (List.flatMap f)) ∧
      rs.flatten.Perm (ws.flatten.flatMap f) := by
  induction rs with
  | nil => exact ⟨[],.refl _,.refl _⟩
  | cons a rs ih =>
    obtain ⟨u,h⟩ := p.row (sub List.mem_cons_self)
    obtain ⟨ws,r,t⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    have head : SameRows [a] [u.flatMap f] := by
      refine ⟨rfl,?_,?_⟩
      · intro w m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨_,List.mem_cons_self,h⟩
      intro w m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,List.mem_cons_self,h⟩
    refine ⟨u :: ws,head.append r,?_⟩
    rw [List.flatten_cons,List.flatten_cons,List.flatMap_append]
    exact h.perm.append t

theorem extract :
    ∃ ws : List (List K), ws.flatten.Perm labels ∧ SameRows rows (ws.map (List.flatMap f)) := by
  obtain ⟨ws,h,t⟩ := p.collect rows (List.Subset.refl _)
  have unique {js : List K} (n : (js.flatMap f).Nodup) : js.Nodup := by
    refine (List.nodup_flatMap.mp n).2.imp ?_
    intro x y dis same
    subst y
    obtain ⟨d,m⟩ := List.exists_mem_of_ne_nil _ (p.present x)
    exact dis m m
  refine ⟨ws,(List.perm_ext_iff_of_nodup (unique (t.nodup p.unique))
    (unique (p.parts.nodup p.unique))).mpr ?_,h⟩
  intro i
  refine ⟨fun _ => p.all i,fun m => ?_⟩
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (p.present i)
  have hit := t.mem_iff.mp (p.parts.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,m,hd⟩))
  obtain ⟨j,mj,hj⟩ := List.mem_flatMap.mp hit
  exact p.owner hj hd ▸ mj

end ConvexOrthogonal.Oracle.Seam.Packing
