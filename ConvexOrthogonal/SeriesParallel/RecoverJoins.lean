import ConvexOrthogonal.SeriesParallel.RecoverBinary

/-! §4.5. Backtracking for each fixed order of the operands.
The P₃ entry reads three states from the cache and constructs its two
internal faces via the same intermediate state as the proof of le:26. -/
namespace ConvexOrthogonal.Recover
open Table Region
variable {E : Type} [DecidableEq E] {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}
  {P Q R : Region E} {a b c : List E} {i j k n : Nat} {s : State u v}

def glue3 {x : State ua va} {y : State ub vb} {z : State uc vc}
    (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (X : Built P x i) (Y : Built Q y j) (Z : Built R z k)
    (ok : Triple.Accepted x y z s) (eq : i+j+k=n) :
    Built (Region.triple P Q R ua va ub vb uc vc u v) s n := by
  have facts : (X.G.edges ++ Y.G.edges ++ Z.G.edges).Nodup ∧ X.G.FollowsRotation ∧
      Y.G.FollowsRotation ∧ Z.G.FollowsRotation := by
    obtain ⟨_,_,_,hp,hq,hr,nd⟩ := tracks
    obtain ⟨eg,rg⟩ := hp _ _ _ X.member
    obtain ⟨eh,rh⟩ := hq _ _ _ Y.member
    obtain ⟨ei,ri⟩ := hr _ _ _ Z.member
    exact ⟨((eg.append eh).append ei).symm.nodup nd,rg,rh,ri⟩
  obtain ⟨edges,rg,rh,ri⟩ := facts
  let A := child X.p _ _ X.state.2.2.2.1 X.state.2.2.2.2 (outside X.state dx).1
  let B := child Y.p _ _ Y.state.2.2.2.1 Y.state.2.2.2.2 (outside Y.state dy).1
  let C := child Z.p _ _ Z.state.2.2.2.1 Z.state.2.2.2.2 (outside Z.state dz).1
  obtain ⟨K,t,ht,hv⟩ := Triple.assembleData X.state Y.state Z.state ok edges A B C
  exact ⟨K,t,⟨X.G,Y.G,Z.G,Triple.Cut.mk A.branch B.branch C.branch edges,
    X.member,Y.member,Z.member,Triple.cover ok A B C edges,
    (Triple.assembled_graph ok edges A B C ht hv).symm,ht.rotation rg rh ri,ht.left,ht.right⟩,
    ht.state,ht.cost.trans (by rw [X.cost,Y.cost,Z.cost,eq])⟩

def series (tracks : Two P Q)
    (dx : Separate u w) (dy : Separate w' v) (A : State u w → Cost) (B : State w' v → Cost)
    (X : ReadBack P A) (Y : ReadBack Q B) :
    ReadBack (Region.series P Q w w') (Enumeration.series A B) := by
  intro s n h
  let t := pair (Enumeration.all u w) (Enumeration.all w' v) (Series.testPair s) A B h
  exact glueS tracks dx dy (X t.x _ t.costs.left) (Y t.y _ t.costs.right)
    ((Series.testPair_iff ..).mp t.ok) t.costs.cost

def parallel (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : ReadBack P A) (Y : ReadBack Q B) :
    ReadBack (Region.parallel P Q ua va ub vb u v) (Parallel.compute (u:=u) (v:=v) A B) := by
  intro s n h
  let t := pair (Enumeration.all ua va) (Enumeration.all ub vb) (Parallel.testPair s) A B h
  exact glueP tracks dx dy (X t.x _ t.costs.left) (Y t.y _ t.costs.right)
    ((Parallel.testPair_iff ..).mp t.ok) t.costs.cost

def triple (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : ReadBack P A) (Y : ReadBack Q B) (Z : ReadBack R C) :
    ReadBack (Region.triple P Q R ua va ub vb uc vc u v)
      (Triple.compute (u:=u) (v:=v) A B C) := by
  intro s n h
  let t := pair ((Enumeration.all ua va).flatMap fun x => (Enumeration.all ub vb).map (x,·))
    (Enumeration.all uc vc) (fun p z => Triple.test s p.1 p.2 z) (Table.paired A B) C h
  let xy := splitCost (A t.x.1) (B t.x.2) t.costs.left
  exact glue3 tracks dx dy dz (X t.x.1 _ xy.left) (Y t.x.2 _ xy.right) (Z t.y _ t.costs.right)
    ((Triple.test_iff ..).mp t.ok) (by rw [xy.cost,t.costs.cost])

end ConvexOrthogonal.Recover
