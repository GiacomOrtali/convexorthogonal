import ConvexOrthogonal.SeriesParallel.ParallelInverse
import ConvexOrthogonal.SeriesParallel.ParallelAcceptance
import ConvexOrthogonal.SeriesParallel.SeriesEquivalence

/-!
# §4.3, le:25. Both orders and equality at every exact cost

In a fixed order, a parent decomposition specifies the two child planes
and their exposed cuts, without specifying the assignments. Its daughter
states and costs can be recovered. The converse builds the decomposition
from the actual children selected by a compatible test. The opposite order
is obtained by exchanging the arguments at both poles.
-/
namespace ConvexOrthogonal.Parallel
variable {E : Type} {G H : Plane E} {p : PartialShape G} {q : PartialShape H}
  {ua va ub vb u v : PoleSpec (Dart E)} {x : State ua va} {y : State ub vb} {s : State u v}
  {a : PortRecord ua} {b : PortRecord va} {tu tv : Join.Turn}

namespace Child
variable (c : Child p a b)

def branch : Branch G where
  left := p.left
  right := p.right
  U := c.U.branch
  V := c.V.branch
  startU := rfl
  startV := rfl
  leftU := rfl
  rightU := rfl
  leftV := rfl
  rightV := rfl
  others := c.others
  split := c.split

theorem dartsU : c.branch.U.darts = a.block := by
  change p.right.start :: a.block.tail = a.block
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp c.U.matchesAt.spec.1.1
  simp [hl]

theorem dartsV : c.branch.V.darts = b.block := by
  change p.left.start :: b.block.tail = b.block
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp c.V.matchesAt.spec.1.1
  simp [hl]
end Child

namespace Gluing
variable (j : Gluing p q x y s tu tv)

def toCut : Cut G H := ⟨j.A.branch,j.B.branch⟩

theorem graph_eq : j.toCut.graph = j.graph := by
  rw [Cut.graph,toCut]
  dsimp only
  rw [j.A.dartsU,j.A.dartsV,j.B.dartsU,j.B.dartsV,← j.atU.blocks,← j.atV.blocks]
  rfl

theorem covers : j.toCut.Covers ua va ub vb u v := by
  rw [Cut.Covers,toCut]
  dsimp only
  rw [j.A.dartsU,j.A.dartsV,j.B.dartsU,j.B.dartsV]
  refine ⟨x.portU.block_perm,?_,x.portV.block_perm,?_,y.portU.block_perm,?_,y.portV.block_perm,?_⟩
  · have eq := x.portU.rest_perm
    rw [j.atU.second] at eq
    exact List.perm_append_comm.trans ((s.portU.rest_perm.symm.append_right _).trans eq)
  · have eq := x.portV.rest_perm
    rw [j.atV.first] at eq
    exact (s.portV.rest_perm.symm.append_left _).trans eq
  · have eq := y.portU.rest_perm
    rw [j.atU.first] at eq
    exact (s.portU.rest_perm.symm.append_left _).trans eq
  · have eq := y.portV.rest_perm
    rw [j.atV.second] at eq
    exact List.perm_append_comm.trans ((s.portV.rest_perm.symm.append_right _).trans eq)

end Gluing

def ParentAt (G H : Plane E) (ua va ub vb : PoleSpec (Dart E)) (s : State u v) (n : Nat) : Prop :=
  ∃ c : Cut G H, c.Covers ua va ub vb u v ∧ c.graph.FollowsRotation ∧
    ∃ z : PartialShape c.graph, c.Sides z ∧ z.HasState s ∧ c.graph.cost z.shape = n

private theorem parent_at {K : Plane E} {z : PartialShape K} {n : Nat}
    (c : Cut G H) (h : c.graph = K) (cov : c.Covers ua va ub vb u v)
    (rot : K.FollowsRotation) (hl : z.left = c.A.left) (hr : z.right = c.B.right)
    (hs : z.HasState s) (hc : K.cost z.shape = n) : ParentAt G H ua va ub vb s n := by
  subst K
  exact ⟨c,cov,rot,z,⟨hl,hr⟩,hs,hc⟩

theorem le_25 (s : State u v) (n : Nat) (ua va ub vb : PoleSpec (Dart E))
    (edges : (G.edges ++ H.edges).Nodup) (rg : G.FollowsRotation) (rh : H.FollowsRotation) :
    ParentAt G H ua va ub vb s n ↔
      ∃ (p : PartialShape G) (q : PartialShape H) (x : State ua va) (y : State ub vb),
        p.HasState x ∧ q.HasState y ∧ Accepted x y s ∧ p.left.start ∉ ua.inside ∧
        q.left.start ∉ ub.inside ∧ G.cost p.shape + H.cost q.shape = n := by
  classical
  constructor
  · rintro ⟨c,cov,_,z,hz,hs,hc⟩
    obtain ⟨p,q,x,y,hx,hy,ok,he,_,_,_,_,_,_,du,dv⟩ := Cut.backward hz cov hs
    exact ⟨p,q,x,y,hx,hy,ok,fun h => du (x.portU.block_perm.mem_iff.mpr h),
      fun h => dv (y.portU.block_perm.mem_iff.mpr h),he.symm.trans hc⟩
  · rintro ⟨p,q,x,y,hx,hy,ok,hu,hv,hc⟩
    have du : p.left.start ∉ x.portU.block := fun h => hu (x.portU.block_perm.mem_iff.mp h)
    have dv : q.left.start ∉ y.portU.block := fun h => hv (y.portU.block_perm.mem_iff.mp h)
    obtain ⟨l,r,j,z,hs,he,_,_,hl,hr,hf⟩ := forward hx hy ok edges du dv
    exact parent_at j.toCut j.graph_eq j.covers (hf rg rh) hl hr hs (he.trans hc)

/-- Two choices of order, sharing the same two child domains and costs. -/
theorem le_25_orders (s : State u v) (n : Nat) (ua va ub vb : PoleSpec (Dart E))
    (edges : (G.edges ++ H.edges).Nodup) (rg : G.FollowsRotation) (rh : H.FollowsRotation) :
    (ParentAt G H ua va ub vb s n ∨ ParentAt H G ub vb ua va s n) ↔
      ∃ (p : PartialShape G) (q : PartialShape H) (x : State ua va) (y : State ub vb),
        p.HasState x ∧ q.HasState y ∧ (Accepted x y s ∨ Accepted y x s) ∧
        p.left.start ∉ ua.inside ∧ q.left.start ∉ ub.inside ∧
        G.cost p.shape + H.cost q.shape = n := by
  rw [le_25 s n ua va ub vb edges rg rh,
    le_25 s n ub vb ua va (List.perm_append_comm.nodup edges) rh rg]
  constructor
  · rintro (⟨p,q,x,y,hx,hy,ok,du,dv,hc⟩ | ⟨q,p,y,x,hy,hx,ok,dv,du,hc⟩)
    · exact ⟨p,q,x,y,hx,hy,.inl ok,du,dv,hc⟩
    · exact ⟨p,q,x,y,hx,hy,.inr ok,du,dv,(Nat.add_comm _ _).trans hc⟩
  · rintro ⟨p,q,x,y,hx,hy,ok|ok,du,dv,hc⟩
    · exact .inl ⟨p,q,x,y,hx,hy,ok,du,dv,hc⟩
    · exact .inr ⟨q,p,y,x,hy,hx,ok,dv,du,(Nat.add_comm _ _).trans hc⟩

end ConvexOrthogonal.Parallel
