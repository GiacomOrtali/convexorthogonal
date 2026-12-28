import ConvexOrthogonal.GeneralBiconnected.DominanceRecover
import ConvexOrthogonal.GeneralBiconnected.MixedCuts
import ConvexOrthogonal.SeriesParallel.RecoverSeal

/-! §5.6. Construct the selected embedding and shape, including
the root edge, when the complement only realizes a better state. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table Recover
variable {E : Type} {G : Plane E} {d : Dart E} {u v : PoleSpec (Dart E)} {k : Key} {n : Nat}

def projectDominance [DecidableEq E] (C : State u v → Cost) (a : Split) (k : Key)
    (h : project true C a k = some n) :
    {q // allowed true a k q = true ∧ C q = some n} :=
  let q := argmin (Enumeration.all u v) (fun q => if allowed true a k q then C q else none) h
  ⟨q.val,by
    have hh := q.property.2
    split at hh
    · exact ⟨by assumption,hh⟩
    · contradiction⟩

theorem winning_dominance {r : Removal G d}
    {a : Split} {w : Word} {p : PartialShape r.graph} {q t : State u v}
    (hw : (types .OI).Valid (edgeWords d w)) (hp : p.HasState t) (dom : t.DominatesState q)
    (left : p.left = r.L) (right : p.right = r.R)
    (ha : allowed true a k q = true)
    (ok : test a (key (edgeWords d w)) k = true) : r.Accepted a w p := by
  obtain ⟨hk,hu,hv,eq,cap⟩ := allowed_iff.mp ha
  have kind := dom.2.2.1.trans hk
  have comp : r.Compatible a p := by
    refine ⟨left,right,hp.1.trans kind,?_,?_⟩
    · rw [← right,← hp.2.2.2.1.spec.2.2,dom.1,hu]
    · rw [← left,← hp.2.2.2.2.spec.2.2,dom.2.1,hv]
  have hl : summary (r.otherSides p.shape).L = t.L := by
    rw [← hp.2.1,PartialShape.L,left]; rfl
  have hr : summary (r.otherSides p.shape).R = t.R := by
    rw [← hp.2.2.1,PartialShape.R,right]; rfl
  obtain ⟨y,req,rfl⟩ := (request_states kind (r.complement_valid comp) hl hr true k).mpr
    ⟨q,dom,eq,cap⟩
  have better : (types .IO).Better (r.otherSides p.shape) y ∧ (types .IO).Three y := req
  have vy : (types .IO).Valid y := ⟨better.1.1.2.1,better.1.2.2.1⟩
  have same := Types.refl hw
  exact ⟨comp,closure_improves same.1 same.2 better.1.1 better.1.2
    ((test_iff a hw vy).mp ok)⟩

end ConvexOrthogonal.Plane.Removal

namespace ConvexOrthogonal.SPQR.Trial
open Plane Plane.Removal Table Recover
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {n : Nat}

def reconstruct [DecidableEq E] (t : Trial D) (hi : Input H)
    (h : Situated H L F A t.wire) (poles : (t.root L).At H)
    (C : State (L t.wire).1 (L t.wire).2 → Cost) (back : Dominance.Read (F t.wire) C)
    (val : sparse edgeLookup (project true C) = some n) : Solution H n := by
  let z := winner edgeLookup (project true C) val
  let w := edgeBack t.dart z.x z.left
  let q := projectDominance C z.a z.y z.right
  let reply := back q.val ((allowed_iff.mp q.property.1).2.2.2.2 rfl) z.j q.property.2
  let x := reply.built
  let c := child x.p _ _ x.state.2.2.2.1 x.state.2.2.2.2 (Region.outside x.state h.side.separate).1
  let r := c.branch.undo t.dart
  let e := c.branch.same t.dart
  let p := e.copy x.p
  have emb := rejoin hi h poles c.branch x.member
  have ok : r.Accepted z.a w.val p :=
    winning_dominance w.property.1 (e.state x.state) reply.dom rfl rfl q.property.1
      (by rw [w.property.2.1]; exact z.ok)
  obtain ⟨cv,hc⟩ := r.insert_valid emb.part ok
  have cost : r.graph.cost p.shape = z.j := (e.cost x.p.shape).symm.trans x.cost
  exact ⟨_,r.insert z.a w.val p,emb,cv,hc.trans (by rw [w.property.2.2.1,cost,z.cost])⟩

end ConvexOrthogonal.SPQR.Trial
