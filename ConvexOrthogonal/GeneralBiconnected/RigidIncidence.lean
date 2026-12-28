import ConvexOrthogonal.GeneralBiconnected.RigidPiece

/-! §5.3. All child placements required by the reverse implication
are obtained from the two fixed lists at the poles and the ordinary
vertex lists. No certificate indexed by the rotations of the child
expansions is needed. -/
namespace ConvexOrthogonal.SPQR.Mixed.Kit.Valid
open Oracle PartialShape Angles
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {Y : RStep.Parts J E}
  {H : Plane E} {A : Wire D → Frame E → Prop} {u v : PoleSpec (Dart E)}
  {q : State u v} {K : Kit J L d q} {eligible chosen : Finset J}
  [DecidableEq E] [DecidableEq J]

theorem incidence (h : K.Valid R F eligible chosen) (sel : R.Selected Y F)
    (ih : ∀ j, Situated H L F A (R.wire j)) (input : H.Input)
    (wire : R.Wired H L u v) (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (hu : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block)
    (hv : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block)
    (hc : chosen ⊆ R.eligible Y q.kind) (chains : K.ChainPorts R) :
    ∃ (P : K.shape.Parts) (_ : K.shape.wiring.Incidence P (R.expand Y).graph
        (R.left Y) (R.right Y) q), K.shape.wiring.view P = R.exposure Y := by
  let P := h.pieces sel ih input hc
  have block : Wiring.Pieces.block P = (R.expand Y).block := by
    funext x
    rcases x with ⟨j,_|_⟩ <;> rfl
  have route : Wiring.Pieces.route P = (R.patch Y).route := by
    funext x
    rcases x with ⟨j,_|_⟩ <;> rfl
  have walk : Wiring.Pieces.walk P = (R.patch Y).walk := by
    unfold Wiring.Pieces.walk Patch.walk
    rw [route]
  have put (j : J) :
      Place (R.expand Y).graph (R.left Y) (R.right Y) q (P j).branch.U (L (R.wire j)).1 ×
      Place (R.expand Y).graph (R.left Y) (R.right Y) q (P j).branch.V (L (R.wire j)).2 :=
    ⟨Classical.choice (sel.place ih input.part wire poles uv hu hv (j,.right)),
      Classical.choice (sel.place ih input.part wire poles uv hu hv (j,.left))⟩
  refine ⟨P,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h.split,K.data.rows.keys,K.data.rows.all⟩,?_⟩
  · rw [h.lists.keys]
    exact .refl _
  · rw [h.lists.vertices,h.lists.keys,block]
    exact .refl _
  · rw [h.lists.inner,h.lists.keys,walk]
    exact .refl _
  · rw [h.lists.paths,walk]
    rfl
  · rw [h.lists.paths,walk]
    rfl
  · intro j k e
    rw [← (h.frozenPorts j k e).1,← (h.frozenPorts j k e).2]
    exact put j
  · intro j x e
    rw [← (chains j x e).1,← (chains j x e).2]
    exact put j
  · intro j x e
    rw [← (h.lensPorts j x e).1,← (h.lensPorts j x e).2]
    exact put j
  · rw [h.lists.keys]
    exact R.order.all
  rw [Wiring.view,RStep.exposure,h.lists.paths,route]

end ConvexOrthogonal.SPQR.Mixed.Kit.Valid

