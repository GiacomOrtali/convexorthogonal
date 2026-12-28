import ConvexOrthogonal.GeneralBiconnected.ContextPacking

/-! §4 le:21(b). Remove the hidden whole rows before reading the
exposed factors. This single construction applies both to interior
vertices of the piece and to its interior face cycles. -/
namespace ConvexOrthogonal.Oracle.Seam.Packing
variable {E K : Type} {rows hidden : List (List (Dart E))} {active : List (Dart E)}
    {labels : List K} {f : K → List (Dart E)}

private theorem from_perm {α : Type} {rs ts : List (List α)} (h : rs.Perm ts) :
    SameRows rs ts :=
  ⟨h.length_eq,fun _ m => ⟨_,h.mem_iff.mp m,.refl _⟩,
    fun _ m => ⟨_,h.mem_iff.mpr m,.refl _⟩⟩

private theorem peel (nd : rows.flatten.Nodup)
    (parts : rows.flatten.Perm (hidden.flatten ++ active))
    (ne : ∀ a ∈ hidden, a ≠ [])
    (whole : ∀ a ∈ hidden, ∃ v ∈ rows, a.IsRotated v) :
    ∃ front, SameRows rows (hidden ++ front) ∧ front.flatten.Perm active ∧
      ∀ v ∈ rows, ∀ d ∈ v, d ∈ active → v ∈ front := by
  induction hidden generalizing rows with
  | nil => exact ⟨rows,.refl _,parts,fun _ m _ _ _ => m⟩
  | cons a old ih =>
    obtain ⟨v,mv,rot⟩ := whole a List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mv
    have order : (l ++ v :: r).Perm (v :: (l ++ r)) := List.perm_middle
    have nd' := order.flatten.nodup nd
    rw [List.flatten_cons,List.nodup_append] at nd'
    have perm := order.flatten.symm.trans parts
    rw [List.flatten_cons,List.flatten_cons,List.append_assoc] at perm
    have cut := (List.perm_append_left_iff a).mp ((rot.perm.append_right _).trans perm)
    have oldRows : ∀ w ∈ old, ∃ z ∈ l ++ r, w.IsRotated z := by
      intro w hw
      obtain ⟨z,mz,p⟩ := whole w (List.mem_cons_of_mem _ hw)
      refine ⟨z,?_,p⟩
      rcases List.mem_cons.mp (order.mem_iff.mp mz) with rfl | m
      · obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil _ (ne w (List.mem_cons_of_mem _ hw))
        exact (nd'.2.2 _ (p.mem_iff.mp h) _
          (cut.mem_iff.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,hw,h⟩))) rfl).elim
      exact m
    obtain ⟨front,eq,rest,keep⟩ := ih nd'.2.1 cut
      (fun _ m => ne _ (List.mem_cons_of_mem _ m)) oldRows
    have head : SameRows [v] [a] := by
      refine ⟨rfl,?_,?_⟩
      · intro w m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨_,List.mem_cons_self,rot.symm⟩
      intro w m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,List.mem_cons_self,rot.symm⟩
    refine ⟨front,(from_perm order).trans (head.append eq),rest,?_⟩
    intro w mw d hd take
    rcases List.mem_cons.mp (order.mem_iff.mp mw) with rfl | m
    · exact (nd'.2.2 _ hd _ (cut.mem_iff.mpr (List.mem_append_right _ take)) rfl).elim
    exact keep _ m d hd take

theorem extract_with_hidden
    (nd : rows.flatten.Nodup)
    (parts : rows.flatten.Perm (hidden.flatten ++ labels.flatMap f))
    (ne : ∀ a ∈ hidden, a ≠ [])
    (whole : ∀ a ∈ hidden, ∃ v ∈ rows, a.IsRotated v)
    (all : ∀ i, i ∈ labels) (present : ∀ i, f i ≠ [])
    (carried : ∀ i, ∃ r ∈ rows, CyclicFactor (f i) r) :
    ∃ ws : List (List K), ws.flatten.Perm labels ∧
      SameRows rows (ws.map (List.flatMap f) ++ hidden) := by
  obtain ⟨front,h,rest,keep⟩ := peel nd parts ne whole
  have p : Packing front labels f := by
    refine ⟨rest.symm.nodup (List.nodup_append.mp (parts.nodup nd)).2.1,rest,all,present,?_⟩
    intro i
    obtain ⟨r,m,cy⟩ := carried i
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (present i)
    exact ⟨r,keep r m d (cy.subset hd) (List.mem_flatMap.mpr ⟨_,all i,hd⟩),cy⟩
  obtain ⟨ws,perm,t⟩ := p.extract
  exact ⟨ws,perm,h.trans ((from_perm List.perm_append_comm).trans (t.append (.refl _)))⟩

end ConvexOrthogonal.Oracle.Seam.Packing
