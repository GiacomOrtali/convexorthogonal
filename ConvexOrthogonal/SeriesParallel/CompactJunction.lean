import ConvexOrthogonal.SeriesParallel.CompactFits

/-! §4.2 le:24, §4.5 th:28. Emit one new rotation at the series
junction. Its two new angles are the final sectors of the two records. -/
namespace ConvexOrthogonal.Recover.Compact.Tape
open Region
variable {E : Type} {P Q : Region E} {u w w' v : PoleSpec (Dart E)}
    {x : State u w} {y : State w' v} {s : State u v}
    {i j n : Nat} {a b : Tape E}

theorem fitEdge (d : Dart E) (w : Word) (hu : u.inside = [d]) (hv : v.inside = [d.twin])
    (ok : Chain.Accepts 4 s w) (cost : w.length = n) :
    Fits (put d w empty) (unitEdge d w hu hv ok cost).p s := by
  refine ⟨rfl,?_,by simp [put,empty]⟩
  have a := s.portU.block_perm
  have b := s.portV.block_perm
  rw [hu] at a
  rw [hv] at b
  rw [a.eq_singleton,b.eq_singleton]
  exact List.Perm.refl _

private theorem reorder {D : Type} {a b c : D} {l k : List D} :
    (c :: ((a :: l) ++ (b :: k))).Perm (a :: b :: c :: (l ++ k)) := by
  rw [List.cons_append]
  exact (List.Perm.swap _ _ _).trans ((List.Perm.trans
    ((show (l ++ (b :: k)).Perm (b :: (l ++ k)) from List.perm_middle).cons c) (.swap _ _ _)).cons a)

theorem fitSeries [DecidableEq E] (X : Built P x i) (Y : Built Q y j)
    (dis : Two P Q) (dx : Separate u w) (dy : Separate w' v)
    (ok : Series.Accepted x y s) (cost : i+j=n) (hx : Fits a X.p x) (hy : Fits b Y.p y) :
    ∃ B : Built (Region.series P Q w w') s n,
      Fits (push (join x.portV y.portU) (append a b)) B.p s := by
  obtain ⟨l,r,hj,hk,hs,hu,hv,hl,hr,sl,sr⟩ := (Series.accepted_iff X.state Y.state).mp ok
  have du := (outside X.state dx).2
  have dv := (outside Y.state dy).1
  obtain ⟨_,_,p,q,nd⟩ := dis
  obtain ⟨eg,rg⟩ := p _ _ _ X.member
  obtain ⟨eh,rh⟩ := q _ _ _ Y.member
  let A := hx.child X.state
  let B := hy.child Y.state
  let k : Series.Gluing X.p Y.p x.portV y.portU l r :=
    ⟨A.V,B.U,hj,(eg.append eh).symm.nodup nd,hk⟩
  refine ⟨⟨k.graph,k.combined hl hr,⟨X.G,Y.G,k.toCut du dv,X.member,Y.member,
    k.covers du dv,(k.graph_eq du dv).symm,k.follows rg rh,rfl,rfl⟩,
    k.state X.state.2.2.2.1 Y.state.2.2.2.2 du dv hl hr hs hu hv sl sr,
    k.cost.trans (by rw [X.cost,Y.cost,cost])⟩,?_,?_,?_⟩
  · change a.words ++ b.words = chunks (X.G.edges ++ Y.G.edges) k.shape
    rw [hx.words_of k.copyA.bends,hy.words_of k.copyB.bends]
    exact List.map_append.symm
  · rw [← hu,← hv]
    simp only [push,append,join,List.map_cons,List.map_append]
    exact reorder
  · intro row m
    change row.2 = angles k.angle row.1
    change row ∈ join x.portV y.portU :: (a.rows ++ b.rows) at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [join_angles _ _ hj]
      change _ = angles k.angle (x.portV.block ++ y.portU.block)
      rw [show angles k.angle (x.portV.block ++ y.portU.block) =
        angles k.angle x.portV.block ++ angles k.angle y.portU.block from List.map_append,
        cut_angles k.A k.copyA,cut_angles k.B k.copyB]
    rcases List.mem_append.mp m with m|m
    · exact hx.series k.A (fun t ht => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
        k.copyA row m
    · exact hy.series k.B (fun t ht => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
        k.copyB row m

end ConvexOrthogonal.Recover.Compact.Tape
