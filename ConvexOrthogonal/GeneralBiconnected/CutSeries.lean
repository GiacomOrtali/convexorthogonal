import ConvexOrthogonal.GeneralBiconnected.CutSums

/-! §4.2. For a triangular S skeleton the real incidences at a
free end coincide with those of the corresponding child. At the
middle vertex the two real blocks are complementary. Use the
intersection property at the opposite edge in each case. -/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d x y : Direction D.tree} {a b : Bool} {v : V}

private theorem sub_eq {i j k t : N} (v : V)
    (h : ∀ z : Dart E, endpoint D z = v → (D.expansion i j z.1 ↔ D.expansion k t z.1)) :
    subset H D i j v = subset H D k t v := by
  classical
  unfold subset
  apply List.filter_congr
  intro z _
  have eq := and_congr_left (h z)
  exact Bool.eq_iff_iff.mpr ⟨fun u => decide_eq_true (eq.mp (of_decide_eq_true u)),
    fun u => decide_eq_true (eq.mpr (of_decide_eq_true u))⟩

theorem agree (c : Cuts D H) (h : D.endAt d a = D.endAt x b)
    (g : ∀ z : Dart E, endpoint D z = D.endAt d a → (SideOf D d z.1 ↔ SideOf D x z.1)) :
    c.spec d a = c.spec x b := by
  have inside : (c.spec d a).inside = (c.spec x b).inside := by
    change subset H D d.src d.dst (D.endAt d a) = subset H D x.src x.dst (D.endAt x b)
    rw [← h]
    exact sub_eq _ g
  have outside : (c.spec d a).outside = (c.spec x b).outside := by
    change subset H D d.dst d.src (D.endAt d a) = subset H D x.dst x.src (D.endAt x b)
    rw [← h]
    apply sub_eq
    intro z hz
    rw [D.partition (D.tree.symm d.edge),D.partition (D.tree.symm x.edge)]
    exact not_congr (g z hz)
  cases l : c.spec d a
  cases r : c.spec x b
  rw [l,r] at inside outside
  congr

theorem excluded (c : Cuts D H) (other : Boundary.Vertex D.endpoints
    (D.expansion d.dst d.src) v) (one : v ≠ D.endAt d a) (two : v ≠ D.endAt d (!a))
    (z : Dart E) (hz : endpoint D z = v) : ¬ SideOf D d z.1 := by
  intro h
  have pole := (c.common d v).mp ⟨RBlocks.incident h hz,other⟩
  cases a
  · exact pole.elim one two
  · exact pole.elim two one

theorem free_end (c : Cuts D H) {t : Bool} (_cx : d.Child x) (cy : d.Child y)
    (cover : ∀ e, SideOf D d e ↔ SideOf D x e ∨ SideOf D y e)
    (u : D.endAt d a = D.endAt x b)
    (one : D.endAt d a ≠ D.endAt y t) (two : D.endAt d a ≠ D.endAt y (!t)) :
    c.spec d a = c.spec x b := by
  apply c.agree u
  intro z hz
  obtain ⟨w,e,he,s⟩ := ((c.common d _).mpr (member d a)).2
  have out : D.expansion y.dst y.src e := (D.partition (D.tree.symm y.edge) e).mpr
    (fun h => Tree.disjoint d.edge (side_le cy h) he)
  rw [cover]
  exact ⟨fun h => h.resolve_right (c.excluded ⟨w,e,out,s⟩ one two z hz),Or.inl⟩

theorem middle (c : Cuts D H) {t : Bool} (cx : d.Child x) (cy : d.Child y) (ne : x ≠ y)
    (cover : ∀ e, SideOf D d e ↔ SideOf D x e ∨ SideOf D y e)
    (meet : D.endAt x a = D.endAt y b)
    (one : D.endAt x a ≠ D.endAt d t) (two : D.endAt x a ≠ D.endAt d (!t)) :
    (c.spec y b).inside.Perm (c.spec x a).outside := by
  have sub : Boundary.Vertex D.endpoints (D.expansion d.src d.dst) (D.endAt x a) := by
    obtain ⟨w,e,he,s⟩ := ((c.common x _).mpr (member x a)).1
    exact ⟨w,e,side_le cx he,s⟩
  apply (List.perm_ext_iff_of_nodup (c.inside_nd _ _)
    (List.nodup_append.mp (c.spec x a).distinct).2.1).mpr
  intro z
  rw [c.inside,(c.port x a).outside,← meet,D.partition (D.tree.symm x.edge)]
  apply and_congr_left
  intro hz
  obtain ⟨f,hf,hg⟩ := c.turned d t
  have inD : SideOf D d z.1 := (D.partition d.edge _).mpr
    (c.excluded (d:=d.flip) (a:=f) sub
      (by rw [hf]; exact one) (by rw [hg]; exact two) z hz)
  exact ⟨fun g f => ne (side_unique cx cy f g),fun g => ((cover _).mp inD).resolve_left g⟩

end ConvexOrthogonal.SPQR.Cuts
