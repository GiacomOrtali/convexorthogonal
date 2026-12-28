import ConvexOrthogonal.PlaneGraphs.CyclicSelectors

/-!
# §3.4, co:14. Parallel edges occur consecutively

A triconnected graph of maximum degree four has room for only one
additional incidence after the choice of a simple representative for
each neighbour. If that incidence were separated from its parallel
copy, changing representative would reverse the order of three
distinct neighbours.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {A V E : Type} {l : List A} {a e : A}

theorem only_removed {k : A → Bool} (lo : 3 ≤ (l.filter k).length) (hi : l.length ≤ 4)
    (he : e ∈ l) (out : k e = false) :
    l.length = 4 ∧ ∀ x ∈ l, x ≠ e → k x := by
  have size := List.length_eq_length_filter_add (l := l) k
  have hm : e ∈ l.filter (!k ·) := List.mem_filter.mpr ⟨he,by simp [out]⟩
  have hp := List.length_pos_of_mem hm
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp
    (show (l.filter (!k ·)).length = 1 by omega)
  rw [eq,List.mem_singleton] at hm
  subst x
  refine ⟨by omega,?_⟩
  intro y hy ne
  by_contra hn
  have h : y ∈ l.filter (!k ·) := List.mem_filter.mpr ⟨hy,by simp [hn]⟩
  rw [eq,List.mem_singleton] at h
  contradiction

theorem adjacent_of_filters (k j : A → Bool) (f : A → V) (nd : l.Nodup)
    (lo : 3 ≤ (l.filter k).length) (lo' : 3 ≤ (l.filter j).length)
    (hi : l.length ≤ 4) (ha : a ∈ l) (he : e ∈ l)
    (ka : k a) (ke : k e = false) (ja : j a = false) (je : j e)
    (eq : f a = f e) (simple : ((l.filter k).map f).Nodup)
    (change : ((l.filter k).map f).IsRotated ((l.filter j).map f)) :
    ∃ b c, (l.IsRotated [a,e,b,c] ∨ l.IsRotated [e,a,b,c]) ∧
      (l.filter k).IsRotated [a,b,c] := by
  obtain ⟨size,kall⟩ := only_removed lo hi he ke
  have jall := (only_removed lo' hi ha ja).2
  obtain ⟨t,ht⟩ := start_at ha
  rw [ht.perm.length_eq,List.length_cons] at size
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (show t.length = 3 by omega)
  have nodup := ht.nodup_iff.mp nd
  have hall := ht.mem_iff.mp he
  have xm : x ∈ l := ht.mem_iff.mpr (by simp)
  have ym : y ∈ l := ht.mem_iff.mpr (by simp)
  have zm : z ∈ l := ht.mem_iff.mpr (by simp)
  have fk := filter_change ht k
  have fj := filter_change ht j
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,not_false_eq_true,
    not_or,or_false] at nodup
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hall
  rcases hall with rfl | rfl | rfl | rfl
  · rw [ke] at ka; contradiction
  · have ky := kall _ ym (Ne.symm nodup.2.1.1)
    have kz := kall _ zm (Ne.symm nodup.2.1.2)
    exact ⟨_,_,.inl ht,by simpa [ka,ke,ky,kz] using fk⟩
  · have kx := kall _ xm nodup.2.1.1
    have kz := kall _ zm (Ne.symm nodup.2.2.1)
    have jx := jall _ xm (Ne.symm nodup.1.1)
    have jz := jall _ zm (Ne.symm nodup.1.2.2)
    simp [ka,ke,kx,kz] at fk
    simp [ja,je,jx,jz] at fj
    have flip := ((fj.map f).symm.trans change.symm).trans (fk.map f)
    have distinct := (fk.map f).nodup_iff.mp simple
    simp only [List.map_cons,List.map_nil,← eq] at flip distinct
    have same := (three_order distinct
      ((show [f a,f z,f x].IsRotated [f x,f a,f z] from
        List.isRotated_concat (f x) [f a,f z]).trans flip)).1
    exact False.elim ((List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [same]))
  · have kx := kall _ xm nodup.2.1.2
    have ky := kall _ ym nodup.2.2.1
    exact ⟨x,y,.inr (ht.trans (List.isRotated_concat _ [a,x,y])),by simpa [ka,ke,kx,ky] using fk⟩

variable {B : Incidence V E} {G H : Plane E} [DecidableEq E] [Fintype V]
  {planar : (V → List V) → Prop}

theorem copies (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (R : B.Rows G) (k : B.Selector)
    {v : V} {d e : Dart E} (hd : d ∈ R.row v) (he : e ∈ R.row v)
    (kd : k.keep d) (ke : k.keep e = false) (eq : B.tip d = B.tip e) :
    ∃ b c, ((R.row v).IsRotated [d,e,b,c] ∨ (R.row v).IsRotated [e,d,b,c]) ∧
      ((R.row v).filter k.keep).IsRotated [d,b,c] := by
  obtain ⟨me,be⟩ := (R.occ _ _).mp he
  obtain ⟨md,bd⟩ := (R.occ _ _).mp hd
  have keys : B.key d.1 = B.key e.1 := by rw [B.key_eq d,B.key_eq e,bd,be,eq]
  have diff : e.1 ≠ d.1 := by
    intro same
    obtain rfl := B.same_edge me (be.trans bd.symm) same
    rw [ke] at kd
    contradiction
  have low (j : B.Selector) : 3 ≤ ((R.row v).filter j.keep).length := by
    simpa [Selector.simple] using j.lower tri R v
  exact adjacent_of_filters k.keep (k.replace e me).keep B.tip (R.nodup v)
    (low _) (low _) (R.upper v) hd he kd ke
    (by simp [Selector.keep,Selector.replace,keys,diff])
    (by simp [Selector.keep,Selector.replace]) eq (k.simple_nodup R v)
    (replace_order tri w del R k e me v)

end ConvexOrthogonal.Plane.Outer.Incidence
