import ConvexOrthogonal.SeriesParallel.CompactParallel
import ConvexOrthogonal.SeriesParallel.CompactJunction

/-! §4.3 le:26 and §4.5 th:28. Two consecutive P₂ identifications
produce the same records as the single ordered P₃ constructor. -/
namespace ConvexOrthogonal.Recover.Compact
open Region Tape
variable {E : Type} [DecidableEq E] {P Q R : Region E}
    {ua va ub vb uc vc u v : PoleSpec (Dart E)}
    {x : State ua va} {y : State ub vb} {z : State uc vc} {s : State u v}
    {i j k n : Nat} {a b c : Tape E}

theorem fitTriple (X : Built P x i) (Y : Built Q y j) (Z : Built R z k)
    (dis : Three P Q R) (ok : Triple.Accepted x y z s) (cost : i+j+k=n)
    (hx : Fits a X.p x) (hy : Fits b Y.p y) (hz : Fits c Z.p z) :
    ∃ B : Built (Region.triple P Q R ua va ub vb uc vc u v) s n,
      Fits (Tape.append (Tape.append a b) c) B.p s := by
  obtain ⟨es,fs,gs,hp,hq,hr,nd⟩ := dis
  obtain ⟨du,dv,m,one,two⟩ := ok.factor
  have pq : Two P Q := ⟨es,fs,hp,hq,(List.nodup_append.mp nd).1⟩
  have pqr : Two (Region.parallel P Q ua va ub vb du dv) R :=
    ⟨es ++ fs,gs,hp.parallel hq,hr,nd⟩
  obtain ⟨M,hm,me,mi,_,_,ml,mr,_⟩ := fitParallel X Y pq one rfl hx hy
  obtain ⟨B,hb,be,bi,bo,bv',bl,br,rot⟩ := fitParallel M Z pqr two cost hm hz
  have edges : (X.G.edges ++ Y.G.edges ++ Z.G.edges).Nodup :=
    (((hp _ _ _ X.member).1.append (hq _ _ _ Y.member).1).append
      (hr _ _ _ Z.member).1).symm.nodup nd
  let A := hx.child X.state
  let C := hy.child Y.state
  let D := hz.child Z.state
  let cut := Triple.Cut.mk A.branch C.branch D.branch edges
  have eqV : cut.graph.vertices = B.G.vertices := by
    rw [cut.vertices_eq,bv']
    change (D.branch.U.darts ++ (C.branch.U.darts ++ A.branch.U.darts)) ::
      ((A.branch.V.darts ++ C.branch.V.darts) ++ D.branch.V.darts) ::
      ((A.others ++ C.others) ++ D.others) = _
    rw [A.dartsU,A.dartsV,C.dartsU,C.dartsV,D.dartsU,D.dartsV,
      ok.1.1,ok.2.1.1,List.append_assoc z.portU.block]
    simp only [Tape.append,List.map_append]
    rfl
  have eq : cut.graph = B.G := by
    have he : cut.graph.edges = B.G.edges := by rw [be,me]; rfl
    have hi : cut.graph.inner = B.G.inner := by rw [bi,mi,mr]; rfl
    have ho : cut.graph.outer = B.G.outer := by rw [bo,ml]; rfl
    change Plane.mk cut.graph.edges cut.graph.vertices cut.graph.inner cut.graph.outer = _
    rw [he,eqV,hi,ho]
  exact ⟨⟨B.G,B.p,⟨X.G,Y.G,Z.G,cut,X.member,Y.member,Z.member,
    Triple.cover ok A C D edges,eq.symm,rot,bl.trans ml,br⟩,B.state,B.cost⟩,hb⟩

theorem Choice.fits (t : Choice E P s n) :
    ∃ B : Built P s n, Fits t.records B.p s := by
  induction t with
  | edge d word hu hv ok cost short =>
    exact ⟨unitEdge d word hu hv ok cost,fitEdge d word hu hv ok cost⟩
  | series dis dx dy a b ok cost ha hb =>
    obtain ⟨X,hx⟩ := ha
    obtain ⟨Y,hy⟩ := hb
    exact fitSeries X Y dis dx dy ok cost hx hy
  | parallel inc dis dx dy a b ok cost ha hb =>
    obtain ⟨X,hx⟩ := ha
    obtain ⟨Y,hy⟩ := hb
    obtain ⟨B,g,_⟩ := fitParallel X Y dis ok cost hx hy
    exact ⟨promote inc B,g⟩
  | triple inc dis dx dy dz a b c ok cost ha hb hc =>
    obtain ⟨X,hx⟩ := ha
    obtain ⟨Y,hy⟩ := hb
    obtain ⟨Z,hz⟩ := hc
    obtain ⟨B,g⟩ := fitTriple X Y Z dis ok cost hx hy hz
    exact ⟨promote inc B,g⟩

end ConvexOrthogonal.Recover.Compact
