import ConvexOrthogonal.SeriesParallel.Region

/-! §4.4. Minima for the actual families of marked planes. In particular
the sides matched by a child must be exactly those of the cut chosen by
its parent. Nothing is postulated about the existence of assignments. -/
namespace ConvexOrthogonal.Region
open Table
variable {E : Type} [DecidableEq E] {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}
  {P Q R : Region E} {a b e : List E}

theorem series_min (hp : Tracks P a) (hq : Tracks Q b) (nd : (a ++ b).Nodup)
    (dx : Separate u w) (dy : Separate w' v) (s : State u v) :
    Enumeration.series (w := w) (w' := w') (Item.table (items P)) (Item.table (items Q)) s =
      Item.table (items (series P Q w w')) s := by
  rw [Enumeration.series_exact,Item.table,exactCost,exactCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨x,y,⟨pg,hx⟩,⟨qh,hy⟩,ok⟩,eq⟩
    obtain ⟨eg,rg⟩ := hp G p.left p.right pg
    obtain ⟨eh,rh⟩ := hq H q.left q.right qh
    have du := (outside hx dx).2
    have dv := (outside hy dy).1
    obtain ⟨l,r,j,z,hs,he,_,_,hl,hr,hf⟩ :=
      Series.forward hx hy ok ((eg.append eh).symm.nodup nd) du dv
    exact ⟨⟨_,z⟩,⟨⟨G,H,j.toCut du dv,pg,qh,j.covers du dv,(j.graph_eq du dv).symm,
      hf rg rh,hl,hr⟩,hs⟩,he.trans eq⟩
  · rintro ⟨⟨K,z⟩,⟨⟨G,H,c,pg,qh,hc,eqK,_,hl,hr⟩,hs⟩,eq⟩
    change K = c.graph at eqK
    subst K
    have sides : c.Sides z := ⟨hl,hr⟩
    obtain ⟨p,q,x,y,hx,hy,ok,he,_,_,pl,pr,ql,qr,_⟩ := Series.Cut.backward sides hc hs
    exact ⟨(⟨G,p⟩,⟨H,q⟩),⟨x,y,⟨show P G p.left p.right by rwa [pl,pr],hx⟩,
      ⟨show Q H q.left q.right by rwa [ql,qr],hy⟩,ok⟩,he.symm.trans eq⟩

theorem parallel_min (hp : Tracks P a) (hq : Tracks Q b) (nd : (a ++ b).Nodup)
    (dx : Separate ua va) (dy : Separate ub vb) (s : State u v) :
    Parallel.compute (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (items P)) (Item.table (items Q)) s =
      Item.table (items (parallel P Q ua va ub vb u v)) s := by
  rw [Parallel.compute_exact,Item.table,exactCost,exactCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨x,y,⟨pg,hx⟩,⟨qh,hy⟩,ok⟩,eq⟩
    obtain ⟨eg,rg⟩ := hp G p.left p.right pg
    obtain ⟨eh,rh⟩ := hq H q.left q.right qh
    obtain ⟨l,r,j,z,hs,he,_,_,hl,hr,hf⟩ := Parallel.forward hx hy ok
      ((eg.append eh).symm.nodup nd) (outside hx dx).1 (outside hy dy).1
    exact ⟨⟨_,z⟩,⟨⟨G,H,j.toCut,pg,qh,j.covers,j.graph_eq.symm,hf rg rh,hl,hr⟩,hs⟩,he.trans eq⟩
  · rintro ⟨⟨K,z⟩,⟨⟨G,H,c,pg,qh,hc,eqK,_,hl,hr⟩,hs⟩,eq⟩
    change K = c.graph at eqK
    subst K
    have sides : c.Sides z := ⟨hl,hr⟩
    obtain ⟨p,q,x,y,hx,hy,ok,he,pl,pr,ql,qr,_⟩ := Parallel.Cut.backward sides hc hs
    exact ⟨(⟨G,p⟩,⟨H,q⟩),⟨x,y,⟨show P G p.left p.right by rwa [pl,pr],hx⟩,
      ⟨show Q H q.left q.right by rwa [ql,qr],hy⟩,ok⟩,he.symm.trans eq⟩

theorem triple_min (hp : Tracks P a) (hq : Tracks Q b) (hr : Tracks R e)
    (nd : (a ++ b ++ e).Nodup) (dx : Separate ua va) (dy : Separate ub vb)
    (dz : Separate uc vc) (s : State u v) :
    Triple.compute (ux := ua) (vx := va) (uy := ub) (vy := vb) (uz := uc) (vz := vc)
      (Item.table (items P)) (Item.table (items Q)) (Item.table (items R)) s =
      Item.table (items (triple P Q R ua va ub vb uc vc u v)) s := by
  rw [Triple.compute_exact,Item.table,exactCost,exactCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨I,r⟩⟩,⟨⟨x,y⟩,z,⟨⟨pg,hx⟩,⟨qh,hy⟩⟩,⟨ri,hz⟩,ok⟩,eq⟩
    obtain ⟨eg,rg⟩ := hp G p.left p.right pg
    obtain ⟨eh,rh⟩ := hq H q.left q.right qh
    obtain ⟨ei,rot⟩ := hr I r.left r.right ri
    obtain ⟨c,hc,pl,pr,ql,qr,rl,rr,t,ht⟩ := Triple.assemble_cut hx hy hz ok
      (((eg.append eh).append ei).symm.nodup nd) (outside hx dx).1 (outside hy dy).1
      (outside hz dz).1
    exact ⟨⟨_,t⟩,⟨⟨G,H,I,c,by rw [pl,pr]; exact pg,by rw [ql,qr]; exact qh,
      by rw [rl,rr]; exact ri,hc,rfl,ht.rotation rg rh rot,ht.left.trans pl.symm,
      ht.right.trans rr.symm⟩,ht.state⟩,ht.cost.trans eq⟩
  · rintro ⟨⟨K,t⟩,⟨⟨G,H,I,c,pg,qh,ri,hc,eqK,_,hl,hr'⟩,hs⟩,eq⟩
    change K = c.graph at eqK
    subst K
    have sides : c.Sides t := ⟨hl,hr'⟩
    obtain ⟨p,q,r,x,y,z,hx,hy,hz,ok,he,_,_,_,pl,pr,ql,qr,rl,rr,_⟩ :=
      Triple.Cut.backward sides hc hs
    exact ⟨((⟨G,p⟩,⟨H,q⟩),⟨I,r⟩),⟨(x,y),z,⟨⟨show P G p.left p.right by rwa [pl,pr],hx⟩,
      ⟨show Q H q.left q.right by rwa [ql,qr],hy⟩⟩,
      ⟨show R I r.left r.right by rwa [rl,rr],hz⟩,ok⟩,he.symm.trans eq⟩

end ConvexOrthogonal.Region
