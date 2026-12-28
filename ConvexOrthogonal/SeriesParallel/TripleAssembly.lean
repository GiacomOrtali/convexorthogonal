import ConvexOrthogonal.SeriesParallel.TripleCut
import ConvexOrthogonal.SeriesParallel.ParallelEquivalence

/-! §4.3, le:26. Identify the constructed parent precisely with the
three-branch incidence description, including the two new faces and
the two pole lists in opposite orders. -/

namespace ConvexOrthogonal.Triple
variable {E : Type} {G H I K : Plane E}
  {p : PartialShape G} {q : PartialShape H} {r : PartialShape I}
  {ux vx uy vy uz vz u v : PoleSpec (Dart E)}
  {x : State ux vx} {y : State uy vy} {z : State uz vz} {s : State u v}

/-- All incidence descriptions of parents in this order, independent of
child assignments. -/
def ParentAt (G H I : Plane E) (ux vx uy vy uz vz : PoleSpec (Dart E))
    (s : State u v) (n : Nat) : Prop :=
  ∃ c : Cut G H I, c.Covers ux vx uy vy uz vz u v ∧ c.graph.FollowsRotation ∧
    ∃ t : PartialShape c.graph, c.Sides t ∧ t.HasState s ∧ c.graph.cost t.shape = n

private theorem complements {a : PortRecord ux} {b : PortRecord uy} {c : PortRecord u}
    {t : Option Letter} (h : a.Parallel b c t) :
    (b.block ++ u.outside).Perm ux.outside ∧ (a.block ++ u.outside).Perm uy.outside := by
  have ha := a.rest_perm
  have hb := b.rest_perm
  rw [h.first] at ha
  rw [h.second] at hb
  exact ⟨(c.rest_perm.symm.append_left _).trans ha,
    List.perm_append_comm.trans ((c.rest_perm.symm.append_right _).trans hb)⟩

theorem cover (h : Accepted x y z s)
    (X : Parallel.Child p x.portU x.portV) (Y : Parallel.Child q y.portU y.portV)
    (Z : Parallel.Child r z.portU z.portV) (edges : (G.edges ++ H.edges ++ I.edges).Nodup) :
    (Cut.mk X.branch Y.branch Z.branch edges).Covers ux vx uy vy uz vz u v := by
  obtain ⟨a,b,m,⟨tu,tv,au,av,_⟩,⟨_,_,bu,bv,_⟩⟩ := h.factor
  refine ⟨a,b,?_,?_⟩
  · let j : Parallel.Gluing p q x y m tu tv :=
      ⟨X,Y,au,av,(List.nodup_append.mp edges).1⟩
    exact j.covers
  · let c := Cut.mk X.branch Y.branch Z.branch edges
    have hu : c.second.A.U.darts = m.portU.block := by
      change Y.branch.U.darts ++ X.branch.U.darts = _
      rw [Y.dartsU,X.dartsU,au.blocks]
    have hv : c.second.A.V.darts = m.portV.block := by
      change X.branch.V.darts ++ Y.branch.V.darts = _
      rw [X.dartsV,Y.dartsV,av.blocks]
    have hz : c.second.B.U.darts = z.portU.block := Z.dartsU
    have hw : c.second.B.V.darts = z.portV.block := Z.dartsV
    change c.second.Covers a b uz vz u v
    rw [Parallel.Cut.Covers,hu,hv,hz,hw]
    exact ⟨m.portU.block_perm,(complements bu).2,m.portV.block_perm,(complements bv).1,
      z.portU.block_perm,(complements bu).1,z.portV.block_perm,(complements bv).2⟩

private theorem transport (c : Cut G H I) (cov : c.Covers ux vx uy vy uz vz u v)
    (he : c.graph = K) {t : PartialShape K}
    (ht : Result p q r s t) (ha : c.X.left = p.left) (hb : c.Z.right = r.right)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) (ri : I.FollowsRotation) :
    ParentAt G H I ux vx uy vy uz vz s (G.cost p.shape + H.cost q.shape + I.cost r.shape) := by
  subst K
  exact ⟨c,cov,ht.rotation rg rh ri,t,⟨ht.left.trans ha.symm,ht.right.trans hb.symm⟩,
    ht.state,ht.cost⟩

theorem assembled_graph (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (X : Parallel.Child p x.portU x.portV) (Y : Parallel.Child q y.portU y.portV)
    (Z : Parallel.Child r z.portU z.portV) {t : PartialShape K}
    (ht : Result p q r s t)
    (hv : K.vertices = s.portU.block :: s.portV.block :: ((X.others ++ Y.others) ++ Z.others)) :
    (Cut.mk X.branch Y.branch Z.branch edges).graph = K := by
  let c := Cut.mk X.branch Y.branch Z.branch edges
  have eqV : c.graph.vertices = K.vertices := by
    rw [c.vertices_eq,hv]
    change (Z.branch.U.darts ++ (Y.branch.U.darts ++ X.branch.U.darts)) ::
      ((X.branch.V.darts ++ Y.branch.V.darts) ++ Z.branch.V.darts) ::
      ((X.others ++ Y.others) ++ Z.others) = _
    rw [X.dartsU,X.dartsV,Y.dartsU,Y.dartsV,Z.dartsU,Z.dartsV,
      h.1.1,h.2.1.1,List.append_assoc z.portU.block]
  have eq : c.graph = K := by
    have he : c.graph.edges = K.edges := ht.edges.symm
    have hi : c.graph.inner = K.inner := ht.inner.symm
    have ho : c.graph.outer = K.outer := ht.outer.symm
    change Plane.mk c.graph.edges c.graph.vertices c.graph.inner c.graph.outer = _
    rw [he,eqV,hi,ho]
  exact eq

theorem assemble_cut (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (dx : p.left.start ∉ x.portU.block) (dy : q.left.start ∉ y.portU.block)
    (dz : r.left.start ∉ z.portU.block) :
    ∃ c : Cut G H I, c.Covers ux vx uy vy uz vz u v ∧
      c.X.left = p.left ∧ c.X.right = p.right ∧ c.Y.left = q.left ∧ c.Y.right = q.right ∧
      c.Z.left = r.left ∧ c.Z.right = r.right ∧ ∃ t : PartialShape c.graph, Result p q r s t := by
  obtain ⟨X,Y,Z,K,t,ht,hv⟩ := forward_detailed hx hy hz h edges dx dy dz
  let c := Cut.mk X.branch Y.branch Z.branch edges
  have eq : c.graph = K := assembled_graph h edges X Y Z ht hv
  subst K
  exact ⟨c,cover h X Y Z edges,rfl,rfl,rfl,rfl,rfl,rfl,t,ht⟩

theorem assemble (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (dx : p.left.start ∉ x.portU.block) (dy : q.left.start ∉ y.portU.block)
    (dz : r.left.start ∉ z.portU.block)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) (ri : I.FollowsRotation) :
    ParentAt G H I ux vx uy vy uz vz s (G.cost p.shape + H.cost q.shape + I.cost r.shape) := by
  obtain ⟨c,hc,hl,_,_,_,_,hr,_,ht⟩ := assemble_cut hx hy hz h edges dx dy dz
  exact transport c hc rfl ht hl hr rg rh ri

end ConvexOrthogonal.Triple
