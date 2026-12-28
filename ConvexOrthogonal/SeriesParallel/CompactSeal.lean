import ConvexOrthogonal.SeriesParallel.CompactCount
import ConvexOrthogonal.SeriesParallel.RecoverSeal

/-!
§4.5 le:27, th:28. Close the compact choices with a single real
edge. The resulting data determine a convex embedding without
access to the DP tables or to the expanded proof plans.
-/
namespace ConvexOrthogonal.Recover.Compact
open Plane Plane.Removal Table Join
variable {E : Type} {H : Plane E} {u v : PoleSpec (Dart E)}
    {P : Region E} {n : Nat}

structure Certificate (H : Plane E) (n : Nat) where
  d : Dart E
  a : Plane.Removal.Split
  w : Word
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  s : State u v
  m : Nat
  P : Region E
  input : H.Input
  root : Rooted H d u v P
  tree : Choice E P s m
  valid : (types .OI).Valid (edgeWords d w)
  short : w.length ≤ 7
  passes : allowed false a (s.L,s.R) s = true
  accepted : test a (key (edgeWords d w)) (s.L,s.R) = true
  cost : w.length + m = n

variable [DecidableEq E]

def close (d : Dart E) (hi : Input H) (h : Rooted H d u v P)
    (C : State u v → Cost) (back : Back P C)
    (val : sparse edgeLookup (project false C) = some n) : Certificate H n := by
  let z := winner edgeLookup (project false C) val
  let w := edgeBack d z.x z.left
  let q := projectBack C z.a z.y z.right
  let x := back q.val z.j q.property.2
  have e : (q.val.L,q.val.R) = z.y := (allowed_iff.mp q.property.1).2.2.2.1
  exact ⟨d,z.a,w.val,u,v,q.val,z.j,P,hi,h,x,w.property.1,w.property.2.2.2,
    by rw [e]; exact q.property.1,by rw [e,w.property.2.1]; exact z.ok,
    by rw [w.property.2.2.1,z.cost]⟩

namespace Certificate
variable (c : Certificate H n)

def decode : Solution H n := by
  let x := c.tree.decode
  let b := child x.p _ _ x.state.2.2.2.1 x.state.2.2.2.2 (Region.outside x.state c.root.separate).1
  let r := b.branch.undo c.d
  let e := b.branch.same c.d
  let p := e.copy x.p
  have emb := Rooted.embeds (s:=c.s) c.input c.root x.member b
  have ok : r.Accepted c.a c.w p :=
    winning_test c.valid (e.state x.state) rfl rfl c.passes c.accepted
  obtain ⟨cv,hc⟩ := r.insert_valid emb.part ok
  have cost : r.graph.cost p.shape = c.m := (e.cost x.p.shape).symm.trans x.cost
  exact ⟨_,r.insert c.a c.w p,emb,cv,hc.trans (by rw [cost,c.cost])⟩

def labels := c.d.1 :: c.tree.labels
def visits := 1 + c.tree.visits

theorem labels_perm : c.labels.Perm H.edges := by
  obtain ⟨t,hp,he,_⟩ := c.root
  have h : Region.Tracks c.P t.edges := hp.symm ▸ t.tracks
  exact ((c.tree.labels_perm h).cons c.d.1).trans he

theorem unique : c.labels.Nodup := c.labels_perm.symm.nodup c.input.part.unique

theorem visits_le (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    c.visits ≤ 2*H.edges.length ∧ c.visits ≤ 4*H.vertices.length := by
  have p := c.labels_perm.length_eq
  rw [labels,List.length_cons] at p
  have := c.tree.visits_le
  have := c.input.part.max_edges deg
  unfold visits
  omega

end Certificate
end ConvexOrthogonal.Recover.Compact
