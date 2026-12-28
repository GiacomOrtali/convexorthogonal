import ConvexOrthogonal.SeriesParallel.SeriesInverse

/-! §4.2, le:24. Both directions use the same domain of series
decompositions, with the same outer sides and the same two orders at w.
The equivalence is for each exact cost, before taking any minimum. -/

namespace ConvexOrthogonal.Series
open PartialShape Join
variable {E : Type} {G H : Plane E} {u w w' v : PoleSpec (Dart E)}
  {p : PartialShape G} {q : PartialShape H} {d : Dart E}
  {a : PortRecord w} {b : PortRecord w'} {l r : Turn}

private theorem Piece.darts_eq (A : Piece p d a) : d :: a.block.tail = a.block := by
  obtain ⟨xs,he⟩ := List.head?_eq_some_iff.mp A.matchesAt.spec.1.1
  simp [he]

def Piece.branch (A : Piece p d a) : Branch G where
  left := p.left
  right := p.right
  d := d
  tail := a.block.tail
  before := A.before
  after := A.after
  others := A.others
  block := A.block.trans A.darts_eq.symm
  split := A.split
  position := A.position
  cut := p.cut
  partition := p.partition
  euler := p.euler

namespace Gluing
variable (j : Gluing p q a b l r) (du : p.right.start ∉ a.block) (dv : q.left.start ∉ b.block)

def toCut (j : Gluing p q a b l r) (du : p.right.start ∉ a.block) (dv : q.left.start ∉ b.block) :
    Cut G H where
  A := j.A.branch
  B := j.B.branch
  left := rfl
  right := rfl
  distinctU := by rw [show j.A.branch.darts = a.block from j.A.darts_eq]; exact du
  distinctV := by rw [show j.B.branch.darts = b.block from j.B.darts_eq]; exact dv

theorem covers : (j.toCut du dv).Covers w w' := by
  have ha : (j.toCut du dv).A.darts = a.block := j.A.darts_eq
  have hb : (j.toCut du dv).B.darts = b.block := j.B.darts_eq
  rw [Cut.Covers, ha, hb]
  exact ⟨a.block_perm, j.sectors.1 ▸ a.rest_perm, b.block_perm, j.sectors.2.1 ▸ b.rest_perm⟩

theorem graph_eq : (j.toCut du dv).graph = j.graph := by
  have ha : (j.toCut du dv).A.darts = a.block := j.A.darts_eq
  have hb : (j.toCut du dv).B.darts = b.block := j.B.darts_eq
  rw [Cut.graph, ha, hb]
  rfl

end Gluing

/-- A representation with its actual series decomposition, outer cuts
and inherited state, without referring to either child assignment. -/
def ParentAt (G H : Plane E) (w w' : PoleSpec (Dart E)) (s : State u v) (n : Nat) : Prop :=
  ∃ c : Cut G H, c.Covers w w' ∧ c.graph.FollowsRotation ∧
    ∃ z : PartialShape c.graph, c.Sides z ∧ z.HasState s ∧ c.graph.cost z.shape = n

private theorem parent_at {K : Plane E} {z : PartialShape K} {s : State u v} {n : Nat}
    (c : Cut G H) (h : c.graph = K) (cov : c.Covers w w') (rot : K.FollowsRotation)
    (hl : z.left = c.B.left.linked c.A.left) (hr : z.right = c.A.right.linked c.B.right)
    (hs : z.HasState s) (hc : K.cost z.shape = n) : ParentAt G H w w' s n := by
  subst K
  exact ⟨c,cov,rot,z,⟨hl,hr⟩,hs,hc⟩

/-- le:24 in the incidence model. The two child planes are fixed, while
the cuts, orders and feasible assignments range over all possibilities.
The full SPQR application also ranges over the child embeddings. -/
theorem le_24 (s : State u v) (n : Nat) (w w' : PoleSpec (Dart E))
    (edges : (G.edges ++ H.edges).Nodup) (rg : G.FollowsRotation) (rh : H.FollowsRotation) :
    ParentAt G H w w' s n ↔
      ∃ (p : PartialShape G) (q : PartialShape H) (x : State u w) (y : State w' v),
        p.HasState x ∧ q.HasState y ∧ Accepted x y s ∧ p.right.start ∉ w.inside ∧
        q.left.start ∉ w'.inside ∧ G.cost p.shape + H.cost q.shape = n := by
  classical
  constructor
  · rintro ⟨c,cov,_,z,hz,hs,hc⟩
    obtain ⟨p,q,x,y,hx,hy,ok,he,_,_,_,_,_,_,_,_,du,dv⟩ := Cut.backward hz cov hs
    exact ⟨p,q,x,y,hx,hy,ok,fun h => du (x.portV.block_perm.mem_iff.mpr h),
      fun h => dv (y.portU.block_perm.mem_iff.mpr h),he.symm.trans hc⟩
  · rintro ⟨p,q,x,y,hx,hy,ok,hu,hv,hc⟩
    have du : p.right.start ∉ x.portV.block := fun h => hu (x.portV.block_perm.mem_iff.mp h)
    have dv : q.left.start ∉ y.portU.block := fun h => hv (y.portU.block_perm.mem_iff.mp h)
    obtain ⟨l,r,j,z,hs,he,_,_,hl,hr,hf⟩ := forward hx hy ok edges du dv
    exact parent_at (j.toCut du dv) (j.graph_eq du dv) (j.covers du dv)
      (hf rg rh) hl hr hs (he.trans hc)

end ConvexOrthogonal.Series

