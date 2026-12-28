import ConvexOrthogonal.SeriesParallel.FrameMerge
import ConvexOrthogonal.SeriesParallel.TripleCutRotation
import ConvexOrthogonal.SeriesParallel.SeriesCutRotation

/-! §4.5 le:all-tables. Every vertex order prescribed by a choice of
P permutations is realized by a member of the marked plane family. -/
namespace ConvexOrthogonal
variable {E : Type} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}

namespace Frame.Builds
variable {A B C : Frame E → Prop} {P Q R : Region E} {a b e : List E}

theorem series (x : Builds A P u w) (y : Builds B Q w' v) (hw : w.Junction w')
    (p : P.Tracks a) (q : Q.Tracks b) (nd : (a ++ b).Nodup) :
    Builds (Two Frame.series A B) (P.series Q w w') u v := by
  rintro _ ⟨i,j,h,k,rfl⟩
  obtain ⟨fx,G,l,r,hg,hx⟩ := x _ h
  obtain ⟨fy,H,m,n,hh,hy⟩ := y _ k
  have edges := ((p _ _ _ hg).1.append (q _ _ _ hh).1).symm.nodup nd
  have rot := (hx.seriesCut hy).follows hx.rot hy.rot
  exact ⟨⟨fx.1,fy.2⟩,_,_,_,⟨G,H,hx.seriesCut hy,hg,hh,hx.series_covers hy fx fy hw,
    rfl,rot,rfl,rfl⟩,hx.series hy edges rot⟩

theorem parallel (x : Builds A P ua va) (y : Builds B Q ub vb)
    (hu : ua.Pair ub u) (hv : va.Pair vb v) (p : P.Tracks a) (q : Q.Tracks b)
    (nd : (a ++ b).Nodup) :
    Builds (Two Frame.parallel A B) (P.parallel Q ua va ub vb u v) u v := by
  rintro _ ⟨i,j,h,k,rfl⟩
  obtain ⟨fx,G,l,r,hg,hx⟩ := x _ h
  obtain ⟨fy,H,m,n,hh,hy⟩ := y _ k
  have edges := ((p _ _ _ hg).1.append (q _ _ _ hh).1).symm.nodup nd
  have rot := (hx.parallelCut hy).follows hx.rot hy.rot
  exact ⟨⟨(fy.1.append fx.1).trans hu.flip.joint,(fx.2.append fy.2).trans hv.joint⟩,
    _,_,_,⟨G,H,hx.parallelCut hy,hg,hh,hx.parallel_covers hy fx fy hu hv,rfl,rot,rfl,rfl⟩,
      hx.parallel hy edges rot⟩

theorem both (x : Builds A P ua va) (y : Builds B Q ub vb)
    (hu : ua.Pair ub u) (hv : va.Pair vb v) (p : P.Tracks a) (q : Q.Tracks b)
    (nd : (a ++ b).Nodup) :
    Builds (Frame.both A B) (P.both Q ua va ub vb u v) u v :=
  (x.parallel y hu hv p q nd).union
    (y.parallel x hu.flip hv.flip q p (List.perm_append_comm.nodup nd))

theorem triple (x : Builds A P ua va) (y : Builds B Q ub vb) (z : Builds C R uc vc)
    (hu : ua.Trio ub uc u) (hv : va.Trio vb vc v) (p : P.Tracks a) (q : Q.Tracks b)
    (s : R.Tracks e) (nd : (a ++ b ++ e).Nodup) :
    Builds (Three A B C) (P.triple Q R ua va ub vb uc vc u v) u v := by
  rintro _ ⟨i,j,k,h,g,t,rfl⟩
  obtain ⟨fx,G,l,r,hg,hx⟩ := x _ h
  obtain ⟨fy,H,m,n,hh,hy⟩ := y _ g
  obtain ⟨fz,I,o,w,hi,hz⟩ := z _ t
  have edges := (((p _ _ _ hg).1.append (q _ _ _ hh).1).append (s _ _ _ hi).1).symm.nodup nd
  have rot := (hx.tripleCut hy hz edges).follows hx.rot hy.rot hz.rot
  have fu : (k.U ++ (j.U ++ i.U)).Perm u.inside :=
    List.perm_append_comm.trans (((fy.1.append fx.1).append fz.1).trans hu.flip.joint)
  exact ⟨⟨fu,((fx.2.append fy.2).append fz.2).trans hv.joint⟩,
    _,_,_,⟨G,H,I,hx.tripleCut hy hz edges,hg,hh,hi,
      hx.triple_covers hy hz edges fx fy fz hu.group hv.group,rfl,rot,rfl,rfl⟩,
    hx.triple hy hz edges rot⟩

private theorem swapLast (h : (a ++ b ++ e).Nodup) : (a ++ e ++ b).Nodup := by
  rw [List.append_assoc] at h ⊢
  exact (List.perm_append_comm.append_left _).nodup h

private theorem swapFirst (h : (a ++ b ++ e).Nodup) : (b ++ a ++ e).Nodup :=
  (List.perm_append_comm.append_right _).nodup h

theorem six (x : Builds A P ua va) (y : Builds B Q ub vb) (z : Builds C R uc vc)
    (hu : ua.Trio ub uc u) (hv : va.Trio vb vc v) (p : P.Tracks a) (q : Q.Tracks b)
    (s : R.Tracks e) (nd : (a ++ b ++ e).Nodup) :
    Builds (Frame.six A B C) (P.six Q R ua va ub vb uc vc u v) u v :=
  (x.triple y z hu hv p q s nd).union
    ((x.triple z y hu.swapLast hv.swapLast p s q (swapLast nd)).union
    ((y.triple x z hu.flip hv.flip q p s (swapFirst nd)).union
    ((y.triple z x hu.flip.swapLast hv.flip.swapLast q s p (swapLast (swapFirst nd))).union
    ((z.triple x y hu.swapLast.flip hv.swapLast.flip s p q (swapFirst (swapLast nd))).union
     (z.triple y x hu.swapLast.flip.swapLast hv.swapLast.flip.swapLast s q p
       (swapLast (swapFirst (swapLast nd))))))))

end Frame.Builds

theorem Plan.builds (t : Plan E u v) (h : t.Wired) (nd : t.edges.Nodup) :
    Frame.Builds t.orders t.region u v := by
  induction t with
  | edge d hu hv => exact .edge hu hv
  | series x y _ ih ig =>
    rw [Plan.Wired] at h
    obtain ⟨i,j,_⟩ := List.nodup_append.mp nd
    exact (ih h.1 i).series (ig h.2.1 j) h.2.2 x.tracks y.tracks nd
  | both x y _ ih ig =>
    rw [Plan.Wired] at h
    obtain ⟨i,j,_⟩ := List.nodup_append.mp nd
    exact (ih h.1 i).both (ig h.2.1 j) h.2.2.1 h.2.2.2 x.tracks y.tracks nd
  | six x y z _ ih ig ik =>
    rw [Plan.Wired] at h
    obtain ⟨ij,k,_⟩ := List.nodup_append.mp nd
    obtain ⟨i,j,_⟩ := List.nodup_append.mp ij
    exact (ih h.1 i).six (ig h.2.1 j) (ik h.2.2.1 k) h.2.2.2.1 h.2.2.2.2
      x.tracks y.tracks z.tracks nd

end ConvexOrthogonal
