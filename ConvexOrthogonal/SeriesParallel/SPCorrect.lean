import ConvexOrthogonal.SeriesParallel.SPSolver
import ConvexOrthogonal.SeriesParallel.EmbeddingInput
import ConvexOrthogonal.SeriesParallel.PlanBranch
import ConvexOrthogonal.SeriesParallel.FullPoles

/-! §4.5 th:28, one-sided coverage. Soundness derives the closed
embedding from the computed marked expansion. Only completeness needs
a topological hypothesis on the possible rotations. -/
namespace ConvexOrthogonal.SPQR.Instructions
open Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)

theorem real_edge_perm (h : Input H) (t : Trial D) :
    (t.dart.1 :: (I.expand ns all t.wire).edges).Perm H.edges := by
  have hn := (I.owns ns all t.wire).1
  have no : t.dart.1 ∉ (I.expand ns all t.wire).edges := by
    rw [trial_edges]; simp
  apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨no,hn⟩) h.part.unique).mpr
  intro e
  rw [List.mem_cons,trial_edges]
  exact ⟨fun _ => h.allEdges e,fun _ => Classical.em _⟩

theorem insert (h : Input H) (poles : ∀ i, Named H (L i).1 (L i).2)
    (t : Trial D) (atH : (t.root L).At H) {G : Plane E} {l r : Side E}
    (pg : (I.expand ns all t.wire).region G l r) :
    ∃ K, Embeds H K ∧ ∃ c : Removal K t.dart, SameCut G c.graph ∧ l = c.L ∧ r = c.R := by
  have labels := I.real_edge_perm ns all h t
  have nd := labels.symm.nodup h.part.unique
  have interior := I.interior ns all (fun i => (poles i).2) t.wire
  have both := I.marked ns all h.part poles t.wire
  let a := I.expand ns all t.wire
  obtain ⟨c,rfl,rfl⟩ := a.branch (List.nodup_cons.mp nd).2 pg
  obtain ⟨pu,pv⟩ := both _ _ _ pg
  have vertices := c.insert_vertices interior pg atH.1 atH.2 (c.insideU pu) (c.insideV pv)
  have edges := (List.Perm.cons t.dart.1 (a.tracks G _ _ pg).1).trans labels
  obtain ⟨part,rot,conn,eul,faces⟩ := valid_of_cut (c.undo t.dart) (c.same t.dart).symm pg nd
  exact ⟨c.insertEdge t.dart,⟨vertices,edges,part,rot,conn,eul,faces,
    face_length (c.undo t.dart) (c.same t.dart).symm pg⟩,
    c.undo t.dart,c.same t.dart,rfl,rfl⟩

structure Complete (H : Plane E) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  darts : ts.map Trial.dart = darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H
  remove : ∀ t ∈ ts, ∀ G, Embeds H G → ∀ r : Removal G t.dart,
    ∃ K, SameCut r.graph K ∧ (I.expand ns all t.wire).region K r.L r.R

variable {I ns all} {ts : List (Trial D)} {order : List (Direction D.tree)}

theorem Complete.coverage (complete : I.Complete ns all H ts) (input : Input H) :
    I.Coverage ns all (Embeds H) H ts where
  darts := complete.darts
  poles := complete.root
  cuts t ht := ⟨fun _ _ _ h _ => I.insert ns all input complete.poles t (complete.root t ht) h,
    complete.remove t ht⟩

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

theorem optimum (input : Input H) (complete : I.Complete ns all H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (three : Bool) (k : Nat) :
    I.solve three order ts = some k ↔
      (∃ G, Embeds H G ∧ ∃ s, G.Convex s ∧ G.cost s = k) ∧
        ∀ G, Embeds H G → ∀ s, G.Convex s → k ≤ G.cost s :=
  I.solve_optimum ns all input.family (complete.coverage input) ok nd full three k

theorem infeasible (input : Input H) (complete : I.Complete ns all H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (three : Bool) :
    I.solve three order ts = none ↔ ¬∃ G, Embeds H G ∧ ∃ s, G.Convex s :=
  I.solve_infeasible ns all input.family (complete.coverage input) ok nd full three

end ConvexOrthogonal.SPQR.Instructions
