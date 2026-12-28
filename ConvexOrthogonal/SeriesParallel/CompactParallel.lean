import ConvexOrthogonal.SeriesParallel.CompactFits

/-!
§4.3 le:25. Both pole blocks are still open. The non-pole
rotations of both children survive unchanged. The explicit graph
equations also enable the factorization of a P₃ join.
-/
namespace ConvexOrthogonal.Recover.Compact.Tape
open Region
variable {E : Type} {P Q : Region E} {ua va ub vb u v : PoleSpec (Dart E)}
    {x : State ua va} {y : State ub vb} {s : State u v}
    {i j n : Nat} {a b : Tape E}

theorem fitParallel [DecidableEq E] (X : Built P x i) (Y : Built Q y j)
    (dis : Two P Q) (ok : Parallel.Accepted x y s) (cost : i+j=n)
    (hx : Fits a X.p x) (hy : Fits b Y.p y) :
    ∃ B : Built (Region.parallel P Q ua va ub vb u v) s n,
      Fits (append a b) B.p s ∧
      B.G.edges = X.G.edges ++ Y.G.edges ∧
      B.G.inner = (X.p.right.darts ++ Y.p.left.darts) :: (X.G.inner ++ Y.G.inner) ∧
      B.G.outer = Y.p.right.darts ++ X.p.left.darts ∧
      B.G.vertices = s.portU.block :: s.portV.block ::
        (a.rows.map Prod.fst ++ b.rows.map Prod.fst) ∧
      B.p.left = X.p.left ∧ B.p.right = Y.p.right ∧ B.G.FollowsRotation := by
  obtain ⟨l,r,hu,hv,hl,_,_,hr,sl,sr,hf⟩ :=
    (Parallel.accepted_iff X.state Y.state).mp ok
  obtain ⟨_,_,p,q,nd⟩ := dis
  obtain ⟨eg,rg⟩ := p _ _ _ X.member
  obtain ⟨eh,rh⟩ := q _ _ _ Y.member
  let k : Parallel.Gluing X.p Y.p x y s l r :=
    ⟨hx.child X.state,hy.child Y.state,hu,hv,(eg.append eh).symm.nodup nd⟩
  refine ⟨⟨k.graph,k.combined hl hr hf,⟨X.G,Y.G,k.toCut,X.member,Y.member,
    k.covers,k.graph_eq.symm,k.follows rg rh,rfl,rfl⟩,k.state hl hr hf sl sr,
    k.cost.trans (by rw [X.cost,Y.cost,cost])⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,k.follows rg rh⟩
  constructor
  · change a.words ++ b.words = chunks (X.G.edges ++ Y.G.edges) k.shape
    rw [hx.words_of k.copyA.bends,hy.words_of k.copyB.bends]
    exact List.map_append.symm
  · simp only [append,List.map_append]
    exact .refl _
  · intro row m
    change row.2 = angles k.angle row.1
    change row ∈ a.rows ++ b.rows at m
    rcases List.mem_append.mp m with m|m
    · exact hx.parallel X.state k.copyA row m
    · exact hy.parallel Y.state k.copyB row m

end ConvexOrthogonal.Recover.Compact.Tape
