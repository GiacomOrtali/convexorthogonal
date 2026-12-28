import ConvexOrthogonal.External.Whitney

/-!
# §3.4, co:14. Rigidity under a change of one edge representative

Changing a single representative does not affect a third vertex. That
vertex has at least three distinct neighbours, so the common reflection
in the simple-graph theorem has to be the identity.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {A V E : Type} {l m : List A} {a b : A}

theorem next_change (h : l.IsRotated m) (step : CyclicNext l a b) : CyclicNext m a b := by
  obtain ⟨_,_,rfl,rfl⟩ := split_rotation h
  exact step.rotate

theorem filter_change (h : l.IsRotated m) (p : A → Bool) :
    (l.filter p).IsRotated (m.filter p) := by
  obtain ⟨_,_,rfl,rfl⟩ := split_rotation h
  rw [List.filter_append,List.filter_append]
  exact List.isRotated_append

theorem start_at (ha : a ∈ l) : ∃ t, l.IsRotated (a::t) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  exact ⟨v ++ u,List.isRotated_append⟩

theorem no_backtrack (nd : l.Nodup) (lo : 3 ≤ l.length)
    (ab : CyclicNext l a b) (ba : CyclicNext l b a) : False := by
  have ha : a ∈ l := by obtain ⟨u,v,rfl,_⟩ := ab; simp
  obtain ⟨t,ht⟩ := start_at ha
  rw [ht.perm.length_eq] at lo
  match t with
  | [] | [_] => simp at lo
  | x :: y :: ys =>
    have hn := ht.nodup_iff.mp nd
    have eq := Route.next_unique hn (next_change ht ab) (show CyclicNext _ a x from
      ⟨[],x::y::ys,rfl,rfl⟩)
    subst b
    have e := Route.next_unique hn (next_change ht ba) (show CyclicNext _ x y from
      ⟨[a],y::ys,rfl,rfl⟩)
    exact (List.nodup_cons.mp hn).1 (by simp [e])

theorem no_reverse (nd : l.Nodup) (lo : 3 ≤ l.length)
    (rev : l.reverse.IsRotated l) : False := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (by intro eq; simp [eq] at lo)
  obtain ⟨_,_,h⟩ := Route.next_exists hx
  exact no_backtrack nd lo h (next_change rev h.reverse)

theorem three_order {x y z u v : A} (nd : [x,u,v].Nodup)
    (h : [x,y,z].IsRotated [x,u,v]) : y = u ∧ z = v := by
  have p := next_change h (show CyclicNext _ x y from ⟨[],[y,z],rfl,rfl⟩)
  have e := Route.next_unique nd p (show CyclicNext _ x u from ⟨[],[u,v],rfl,rfl⟩)
  subst y
  have q := next_change h (show CyclicNext _ u z from ⟨[x],[z],rfl,rfl⟩)
  exact ⟨rfl,Route.next_unique nd q ⟨[x],[v],rfl,rfl⟩⟩

variable {B : Incidence V E} {G H : Plane E} [DecidableEq E] [Fintype V]
  {planar : (V → List V) → Prop}

theorem whitney (tri : B.Triconnected) (w : External.Whitney B planar)
    (d : External.DeleteCopies B planar) (R : B.Rows G) (S : B.Rows H)
    (k j : B.Selector) :
    ∃ b, ∀ v, (order b (k.simple R v)).IsRotated (j.simple S v) :=
  w tri _ _ (k.simple_nodup R) (k.simple_mem R) (d tri R k)
    (j.simple_nodup S) (j.simple_mem S) (d tri S j)

theorem replace_order (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (R : B.Rows G) (k : B.Selector)
    (d : Dart E) (hd : d.1 ∈ B.edges) (v) :
    (k.simple R v).IsRotated ((k.replace d hd).simple R v) := by
  obtain ⟨b,hb⟩ := whitney tri w del R R k (k.replace d hd)
  cases b
  · exact hb v
  · obtain ⟨z,_,hz,ht⟩ := tri.third v (B.base d) (B.tip d)
    have eq : (k.replace d hd).simple R z = k.simple R z := by
      unfold Selector.simple
      congr 1
      apply List.filter_congr
      intro e he
      have ne : B.key e.1 ≠ B.key d.1 := by
        rw [B.key_eq e,B.key_eq d,((R.occ _ _).mp he).2,ne_eq,Sym2.eq_iff]
        simp [hz,ht]
      simp [Selector.keep,Selector.replace,ne]
    specialize hb z
    rw [eq] at hb
    exact False.elim (no_reverse (k.simple_nodup _ _) (k.lower tri _ _) hb)

end ConvexOrthogonal.Plane.Outer.Incidence
