import ConvexOrthogonal.SeriesParallel.RecoverClosure
import ConvexOrthogonal.SeriesParallel.RecoverBinary
import ConvexOrthogonal.SeriesParallel.EmbeddingInput

/-! §4.5 le:27. Construct the selected embedding and its entire shape.
The semantic plan is used only in the proof of the interface. -/
namespace ConvexOrthogonal.Recover
open Plane Plane.Removal Table
variable {E : Type} {G H : Plane E} {d : Dart E}
    {u v : PoleSpec (Dart E)} {s : State u v} {P : Region E} {n : Nat}

structure Solution (H : Plane E) (n : Nat) where
  graph : Plane E
  shape : Shape E
  embeds : Embeds H graph
  convex : graph.Convex shape
  cost : graph.cost shape = n

/-- Admissible incidence conditions on the rerooted subproblem.
The certificate says nothing about angles, bends or optimality. -/
def Rooted (H : Plane E) (d : Dart E) (u v : PoleSpec (Dart E)) (P : Region E) : Prop :=
  ∃ t : Plan E u v, P = t.region ∧ (d.1 :: t.edges).Perm H.edges ∧
    Region.Interior H t.region ∧ PoleAt H d.twin u ∧ PoleAt H d v

theorem Rooted.separate (h : Rooted H d u v P) : Region.Separate u v := by
  obtain ⟨t,_⟩ := h
  exact t.separate

theorem Rooted.embeds (hi : Input H) (h : Rooted H d u v P) {p : PartialShape G}
    (hg : P G p.left p.right) (c : Parallel.Child p s.portU s.portV) :
    Embeds H (c.branch.insertEdge d) := by
  obtain ⟨t,rfl,edges,hp,hu,hv⟩ := h
  have a : c.branch.U.darts.Perm u.inside := by rw [c.dartsU]; exact s.portU.block_perm
  have b : c.branch.V.darts.Perm v.inside := by rw [c.dartsV]; exact s.portV.block_perm
  have vertices := c.branch.insert_vertices hp hg hu hv a b
  have labels := (List.Perm.cons d.1 (t.tracks G _ _ hg).1).trans edges
  obtain ⟨part,rot,conn,eul,faces⟩ := valid_of_cut (c.branch.undo d) (c.branch.same d).symm hg
    (edges.symm.nodup hi.part.unique)
  exact ⟨vertices,labels,part,rot,conn,eul,faces,face_length (c.branch.undo d) (c.branch.same d).symm hg⟩

def closeEdge [DecidableEq E] (d : Dart E) (hi : Input H) (h : Rooted H d u v P)
    (C : State u v → Cost) (back : ReadBack P C)
    (val : sparse edgeLookup (project false C) = some n) : Solution H n := by
  let z := winner edgeLookup (project false C) val
  let w := edgeBack d z.x z.left
  let q := projectBack C z.a z.y z.right
  let x := back q.val z.j q.property.2
  let c := child x.p _ _ x.state.2.2.2.1 x.state.2.2.2.2 (Region.outside x.state h.separate).1
  let r := c.branch.undo d
  let e := c.branch.same d
  let p := e.copy x.p
  have emb := Rooted.embeds (s:=q.val) hi h x.member c
  have ok : r.Accepted z.a w.val p :=
    winning_test w.property.1 (e.state x.state) rfl rfl q.property.1
      (by rw [w.property.2.1]; exact z.ok)
  obtain ⟨cv,hc⟩ := r.insert_valid emb.part ok
  have cost : r.graph.cost p.shape = z.j := (e.cost x.p.shape).symm.trans x.cost
  exact ⟨_,r.insert z.a w.val p,emb,cv,hc.trans (by rw [w.property.2.2.1,cost,z.cost])⟩

end ConvexOrthogonal.Recover
