import ConvexOrthogonal.PlaneGraphs.ParallelLinks

/-!
# §3.4, co:14. Local bijections on parallel copies

Use the common simple rotation to match representatives. Where there is
an additional port, possibly interchange the two copies to match the
order within the pair. All other ports keep their labels.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {A V E : Type} {l m : List A}

private theorem unmap {f : A → V} (eq : l.map f = m.map f)
    (inj : ∀ x ∈ l, ∀ y ∈ m, f x = f y → x = y) : l = m := by
  induction l generalizing m with
  | nil => simpa using eq
  | cons x l ih =>
    cases m with
    | nil => contradiction
    | cons y m =>
      obtain ⟨he,ht⟩ := List.cons.inj eq
      exact congrArg₂ List.cons (inj x (by simp) y (by simp) he)
        (ih ht fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))

private theorem unmap_order {f : A → V} (eq : (l.map f).IsRotated (m.map f))
    (inj : ∀ x ∈ l, ∀ y ∈ m, f x = f y → x = y) : l.IsRotated m := by
  obtain ⟨n,h⟩ := eq
  rw [← List.map_rotate] at h
  exact ⟨n,unmap h (fun a ha => inj _ (List.mem_rotate.mp ha))⟩

theorem order_mem (r : Bool) (x : A) (l : List A) : x ∈ order r l ↔ x ∈ l := by
  cases r <;> simp [order]

theorem order_map (r : Bool) (p : A → V) (l : List A) :
    (order r l).map p = order r (l.map p) := by
  cases r <;> simp [order]

theorem order_filter (r : Bool) (k : A → Bool) (l : List A) :
    (order r l).filter k = order r (l.filter k) := by
  cases r <;> simp [order]

variable {B : Incidence V E} {G H : Plane E}
  (R : B.Rows G) (S : B.Rows H) (r : Bool) (v : V)

structure LocalLabels where
  act : Dart E → Dart E
  undo : Function.Involutive act
  target : ∀ d, B.tip (act d) = B.tip d
  outside : ∀ d ∉ R.row v, act d = d
  cycle : ((order r (R.row v)).map act).IsRotated (S.row v)

variable [DecidableEq E] (k : B.Selector)

theorem representatives (h : (order r (k.simple R v)).IsRotated (k.simple S v)) :
    ((order r (R.row v)).filter k.keep).IsRotated ((S.row v).filter k.keep) := by
  apply unmap_order (f := B.tip)
  · rw [order_filter,order_map]
    exact h
  · simp only [List.mem_filter,order_mem,R.occ,S.occ]
    rintro d ⟨⟨hd,hb⟩,kd⟩ e ⟨⟨_,he⟩,ke⟩ eq
    exact k.unique hd (hb.trans he.symm) eq kd ke

variable [Fintype V] {planar : (V → List V) → Prop}

private theorem reflected_copies (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) {d e : Dart E}
    (hd : d ∈ R.row v) (he : e ∈ R.row v)
    (kd : k.keep d) (ke : k.keep e = false) (eq : B.tip d = B.tip e) :
    ∃ b c, ((order r (R.row v)).IsRotated [d,e,b,c] ∨
      (order r (R.row v)).IsRotated [e,d,b,c]) ∧
      ((order r (R.row v)).filter k.keep).IsRotated [d,b,c] := by
  rw [order_filter]
  obtain ⟨x,y,h,hf⟩ := copies tri w del R k hd he kd ke eq
  cases r
  · exact ⟨x,y,h,hf⟩
  · refine ⟨y,x,?_,hf.reverse.trans (List.isRotated_concat d [y,x])⟩
    rcases h with h | h
    · exact .inr (h.reverse.trans (List.isRotated_append (l := [y,x]) (l' := [e,d])))
    · exact .inl (h.reverse.trans (List.isRotated_append (l := [y,x]) (l' := [d,e])))

theorem local_labels (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar)
    (h : (order r (k.simple R v)).IsRotated (k.simple S v)) :
    Nonempty (LocalLabels R S r v) := by
  have align := representatives R S r v k h
  have idWorks (same : (order r (R.row v)).IsRotated (S.row v)) :
      Nonempty (LocalLabels R S r v) :=
    ⟨⟨id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,by simpa using same⟩⟩
  by_cases all : ∀ e ∈ R.row v, k.keep e
  · have all' : ∀ e ∈ S.row v, k.keep e := fun _ h => all _ ((S.mem R).mp h)
    rw [order_filter,List.filter_eq_self.mpr all,List.filter_eq_self.mpr all'] at align
    exact idWorks align
  push Not at all
  obtain ⟨e,he,ke⟩ := all
  have ke := Bool.eq_false_iff.mpr ke
  obtain ⟨me,be⟩ := (R.occ _ _).mp he
  obtain ⟨d,md,bd,eq,kd⟩ := k.lift me
  have hd := (R.occ v d).mpr ⟨md,bd.trans be⟩
  obtain ⟨b,c,hR,hR'⟩ := reflected_copies R r v k tri w del hd he kd ke eq
  obtain ⟨x,y,hS,hS'⟩ := copies tri w del S k ((R.mem S).mp hd) ((R.mem S).mp he) kd ke eq
  obtain ⟨rfl,rfl⟩ := three_order (hS'.nodup_iff.mp ((S.nodup v).filter _))
    ((hR'.symm.trans align).trans hS')
  have swapWorks (cycle : ((order r (R.row v)).map (Equiv.swap d e)).IsRotated (S.row v)) :
      Nonempty (LocalLabels R S r v) := by
    refine ⟨⟨Equiv.swap d e,Equiv.swap_apply_self _ _,?_,?_,cycle⟩⟩
    · intro a
      rw [Equiv.swap_apply_def]
      split_ifs <;> grind
    · exact fun a ha => Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
  rcases hR with hR | hR <;> rcases hS with hS | hS
  · exact idWorks (hR.trans hS.symm)
  · apply swapWorks
    apply (hR.map _).trans
    have nd := hS.nodup_iff.mp (S.nodup v)
    simp at nd
    convert hS.symm using 1
    simp [Equiv.swap_apply_def]
    grind
  · apply swapWorks
    apply (hR.map _).trans
    have nd := hS.nodup_iff.mp (S.nodup v)
    simp at nd
    convert hS.symm using 1
    simp [Equiv.swap_apply_def]
    grind
  · exact idWorks (hR.trans hS.symm)

end ConvexOrthogonal.Plane.Outer.Incidence
