import ConvexOrthogonal.GeneralBiconnected.CutSums

/-! §4.3. At a parallel skeleton each child has the same two
poles. This alone determines all three or four real incidence
blocks and their complements at either end. -/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} (c : Cuts D H) {a b f g : Bool}

theorem pair (c : Cuts D H) (p : PairIn D d) (k : D.kind d.src = .P)
    (u : D.endAt d a = D.endAt p.x.1 b) (v : D.endAt d a = D.endAt p.y.1 f) :
    (c.spec p.x.1 b).Pair (c.spec p.y.1 f) (c.spec d a) := by
  have nd := List.nodup_append.mpr ⟨c.inside_nd _ b,c.inside_nd _ f,
    List.disjoint_iff_ne.mp (c.apart p.cx p.cy p.ne b f)⟩
  have joint := (List.perm_ext_iff_of_nodup nd (c.inside_nd d a)).mpr (by
    intro x
    rw [List.mem_append,c.inside,c.inside,c.inside,← u,← v,p.split (by simp [k])]
    tauto)
  exact ⟨joint,c.outside u joint,c.outside v (List.perm_append_comm.trans joint)⟩

theorem trio (c : Cuts D H) (p : TripleIn D d) (k : D.kind d.src = .P)
    (u : D.endAt d a = D.endAt p.x.1 b) (v : D.endAt d a = D.endAt p.y.1 f)
    (w : D.endAt d a = D.endAt p.z.1 g) :
    (c.spec p.x.1 b).Trio (c.spec p.y.1 f) (c.spec p.z.1 g) (c.spec d a) := by
  have xy := List.nodup_append.mpr ⟨c.inside_nd _ b,c.inside_nd _ f,
    List.disjoint_iff_ne.mp (c.apart p.cx p.cy p.xy b f)⟩
  have nd : ((c.spec p.x.1 b).inside ++ (c.spec p.y.1 f).inside ++
      (c.spec p.z.1 g).inside).Nodup := by
    refine List.nodup_append.mpr ⟨xy,c.inside_nd _ _,?_⟩
    intro x hx y hy e
    subst y
    rcases List.mem_append.mp hx with h|h
    · exact List.disjoint_left.mp (c.apart p.cx p.cz p.xz b g) h hy
    · exact List.disjoint_left.mp (c.apart p.cy p.cz p.yz f g) h hy
  have joint := (List.perm_ext_iff_of_nodup nd (c.inside_nd d a)).mpr (by
    intro x
    rw [List.mem_append,List.mem_append,c.inside,c.inside,c.inside,c.inside,
      ← u,← v,← w,p.split (by simp [k])]
    tauto)
  refine ⟨joint,c.outside u ?_,c.outside v ?_,c.outside w (List.perm_append_comm.trans joint)⟩
  · rw [← List.append_assoc]
    exact joint
  · rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans joint

def Aligned (D : Data N E V) (x y : Wire D) :=
  D.endAt x.1 x.2 = D.endAt y.1 y.2 ∧ D.endAt x.1 (!x.2) = D.endAt y.1 (!y.2)

variable {i : Wire D}

theorem both (c : Cuts D H) (p : PairIn D i.1) (k : D.kind i.1.src = .P)
    (x : Aligned D i p.x) (y : Aligned D i p.y) :
    (Gate.both k p (c.separate i) (L:=c.ports)).Wired :=
  ⟨c.pair p k x.1 y.1,c.pair p k x.2 y.2⟩

theorem six (c : Cuts D H) (p : TripleIn D i.1) (k : D.kind i.1.src = .P)
    (x : Aligned D i p.x) (y : Aligned D i p.y) (z : Aligned D i p.z) :
    (Gate.six k p (c.separate i) (L:=c.ports)).Wired :=
  ⟨c.trio p k x.1 y.1 z.1,c.trio p k x.2 y.2 z.2⟩

end ConvexOrthogonal.SPQR.Cuts
