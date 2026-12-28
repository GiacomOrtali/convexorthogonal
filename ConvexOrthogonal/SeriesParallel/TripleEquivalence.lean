import ConvexOrthogonal.SeriesParallel.TripleAssembly
import ConvexOrthogonal.SeriesParallel.ParallelInverse

/-! §4.3, le:26. Reverse construction and equivalence in one order.
The intermediate cut and its two branch records concern incidences only.
All the intermediate and child partial shapes are obtained by restriction
from the given parent. -/

namespace ConvexOrthogonal.Triple
variable {E : Type} {G H I : Plane E}
  {ux vx uy vy uz vz u v : PoleSpec (Dart E)} {s : State u v}

/-- Recover each child with the original assignment on all its edges and
the two selected sides of its branch. -/
theorem Cut.backward {c : Cut G H I} {t : PartialShape c.graph}
    (ht : c.Sides t) (cov : c.Covers ux vx uy vy uz vz u v) (hs : t.HasState s) :
    ∃ (p : PartialShape G) (q : PartialShape H) (r : PartialShape I)
      (x : State ux vx) (y : State uy vy) (z : State uz vz),
      p.HasState x ∧ q.HasState y ∧ r.HasState z ∧ Accepted x y z s ∧
      c.graph.cost t.shape = G.cost p.shape + H.cost q.shape + I.cost r.shape ∧
      p.shape = t.shape ∧ q.shape = t.shape ∧ r.shape = t.shape ∧
      p.left = c.X.left ∧ p.right = c.X.right ∧ q.left = c.Y.left ∧
      q.right = c.Y.right ∧ r.left = c.Z.left ∧ r.right = c.Z.right ∧
      p.left.start ∉ x.portU.block ∧ q.left.start ∉ y.portU.block ∧
      r.left.start ∉ z.portU.block := by
  classical
  obtain ⟨a,b,cov₁,cov₂⟩ := cov
  have ht₂ : c.second.Sides t := ⟨ht.1,ht.2⟩
  obtain ⟨pq,r,m,z,hm,hz,ok₂,h₂,ml,mr,rl,rr,em,er,_,dz⟩ :=
    Parallel.Cut.backward ht₂ cov₂ hs
  have ht₁ : c.first.Sides pq := ⟨ml,mr⟩
  obtain ⟨p,q,x,y,hx,hy,ok₁,h₁,pl,pr,ql,qr,ep,eq,dx,dy⟩ :=
    Parallel.Cut.backward ht₁ cov₁ hm
  exact ⟨p,q,r,x,y,z,hx,hy,hz,of_pair ok₁ ok₂,
    h₂.trans (congrArg (· + I.cost r.shape) h₁),ep.trans em,eq.trans em,er,
    pl,pr,ql,qr,rl,rr,dx,dy,dz⟩

/-- Cost attainable by some triple of ordered child assignments. -/
def ChildrenAt (G H I : Plane E) (ux vx uy vy uz vz : PoleSpec (Dart E))
    (s : State u v) (n : Nat) : Prop :=
  ∃ (p : PartialShape G) (q : PartialShape H) (r : PartialShape I)
    (x : State ux vx) (y : State uy vy) (z : State uz vz),
    p.HasState x ∧ q.HasState y ∧ r.HasState z ∧ Accepted x y z s ∧
    p.left.start ∉ ux.inside ∧ q.left.start ∉ uy.inside ∧ r.left.start ∉ uz.inside ∧
    G.cost p.shape + H.cost q.shape + I.cost r.shape = n

theorem le_26_ordered (s : State u v) (n : Nat) (ux vx uy vy uz vz : PoleSpec (Dart E))
    (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) (ri : I.FollowsRotation) :
    ParentAt G H I ux vx uy vy uz vz s n ↔ ChildrenAt G H I ux vx uy vy uz vz s n := by
  constructor
  · rintro ⟨c,cov,_,t,ht,hs,hc⟩
    obtain ⟨p,q,r,x,y,z,hx,hy,hz,h,he,_,_,_,_,_,_,_,_,_,dx,dy,dz⟩ :=
      Cut.backward ht cov hs
    exact ⟨p,q,r,x,y,z,hx,hy,hz,h,fun e => dx (x.portU.block_perm.mem_iff.mpr e),
      fun e => dy (y.portU.block_perm.mem_iff.mpr e),
      fun e => dz (z.portU.block_perm.mem_iff.mpr e),he.symm.trans hc⟩
  · rintro ⟨p,q,r,x,y,z,hx,hy,hz,h,dx,dy,dz,rfl⟩
    exact assemble hx hy hz h edges (fun e => dx (x.portU.block_perm.mem_iff.mp e))
      (fun e => dy (y.portU.block_perm.mem_iff.mp e))
      (fun e => dz (z.portU.block_perm.mem_iff.mp e)) rg rh ri

end ConvexOrthogonal.Triple

