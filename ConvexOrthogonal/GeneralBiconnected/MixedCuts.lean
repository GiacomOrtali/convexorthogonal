import ConvexOrthogonal.GeneralBiconnected.MixedSurface

/-! §5.6. Reduce coverage of the complementary marked planes to
coverage of vertex orders. This argument works even if the complement
has bridges, including the case of just one edge. -/
namespace ConvexOrthogonal.SPQR.Trial
open Plane Plane.Removal
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H G : Plane E} {A : Wire D → Frame E → Prop} {t : Trial D}

def Orders (t : Trial D) (H : Plane E) (A : Wire D → Frame E → Prop) : Prop :=
  ∀ K, Embeds H K → ∃ f, A t.wire f ∧ SameRows K.vertices (f.close t.dart)

theorem labels (hi : Input H) (h : Situated H L F A t.wire)
    {l r : Side E} (pg : F t.wire G l r) :
    (t.dart.1 :: G.edges).Perm H.edges ∧ G.FollowsRotation := by
  obtain ⟨es,own,track⟩ := h.side.edges
  have eq (e : E) : e ∈ es ↔ e ≠ t.dart.1 := by
    rw [own.2]
    have he := t.wire.1.edge
    rw [t.destination] at he ⊢
    exact D.complement _ (D.tree.symm he) _
  have no : t.dart.1 ∉ es := by rw [eq]; simp
  obtain ⟨edges,rot⟩ := track _ _ _ pg
  refine ⟨(List.Perm.cons t.dart.1 edges).trans ?_,rot⟩
  apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨no,own.1⟩) hi.part.unique).mpr
  intro e
  rw [List.mem_cons,eq]
  exact ⟨fun _ => hi.allEdges e,fun _ => Classical.em _⟩

theorem rejoin (hi : Input H) (h : Situated H L F A t.wire) (poles : (t.root L).At H)
    (c : Parallel.Branch G) (pg : F t.wire G c.left c.right) :
    Embeds H (c.insertEdge t.dart) := by
  obtain ⟨edges,rot⟩ := labels hi h pg
  have no := (List.nodup_cons.mp (edges.symm.nodup hi.part.unique)).1
  obtain ⟨pu,pv⟩ := h.marked _ _ _ pg
  have vertices := c.insert_vertices h.interior pg poles.1 poles.2 (c.insideU pu) (c.insideV pv)
  let a := c.undo t.dart
  have same : SameCut G a.graph := c.same _
  have hp := a.insert_partitions same.target (fun hx => no (same.edges.mem_iff.mpr hx))
  refine ⟨vertices,edges,hp,(a.rotation_iff hp).mpr (same.follows rot),
    a.insert_connected same.target (same.connected (h.connected _ _ _ pg)),
    a.insert_euler (same.euler (h.euler _ _ _ pg)),
    (a.simple_faces_iff hp).mpr (same.regular (h.regular _ _ _ pg)),?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [a.outerCut.perm.length_eq]
    simp [Side.darts]
  rcases List.mem_cons.mp (a.fs.mem_iff.mp hf) with rfl | hf
  · rw [a.innerCut.perm.length_eq]
    simp [Side.darts]
  · obtain ⟨g,hg,e⟩ := same.inner.toLeft _ hf
    rw [← e.perm.length_eq]
    exact h.lengths _ _ _ pg _ hg

theorem cuts (hi : Input H) (h : Situated H L F A t.wire) (poles : (t.root L).At H)
    (orders : t.Orders H A) : CoversCuts (F t.wire) (Embeds H) t.dart := by
  constructor
  · intro K l r pk part
    obtain ⟨c,rfl,rfl⟩ := Plane.branch_exists part (h.euler _ _ _ pk) (h.outer _ _ _ pk)
      (h.regular _ _ _ pk)
    exact ⟨_,rejoin hi h poles c pk,c.undo t.dart,c.same t.dart,rfl,rfl⟩
  · intro G hg r
    obtain ⟨f,choice,rot⟩ := orders G hg
    obtain ⟨_,K,l,m,pk,z⟩ := h.builds f choice
    let c := z.branch
    have cmp : SameRows G.vertices (c.insertEdge t.dart).vertices := by
      rw [show (c.insertEdge t.dart).vertices = f.close t.dart from z.close_eq t.dart]
      exact rot
    have hk := rejoin hi h poles c pk
    have ne {B : Plane E} (p : Embeds H B) : ∀ a ∈ B.inner, a ≠ [] := by
      intro a ha
      have := p.faceSize a (List.mem_cons_of_mem _ ha)
      rintro rfl
      contradiction
    obtain ⟨eq,hl,hr⟩ := r.same_cut (c.undo t.dart) hg.part hk.part hg.rot hk.rot hg.euler
      hk.euler cmp (ne hg) (ne hk)
    refine ⟨K,eq.trans (c.same t.dart).symm,?_⟩
    rw [hl,hr]
    exact pk

end ConvexOrthogonal.SPQR.Trial
