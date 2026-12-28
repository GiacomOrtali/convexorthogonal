import ConvexOrthogonal.GeneralBiconnected.RigidLens
import ConvexOrthogonal.GeneralBiconnected.RigidEvaluation

/-! §5.3. The lists specifying the source of every chain, lens or
frozen edge determine a decomposition into pieces of the actual
expansion. This is independent of the assignment of bend words. -/
namespace ConvexOrthogonal.SPQR.Mixed.Kit
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {Y : RStep.Parts J E}
  {H : Plane E} {A : Wire D → Frame E → Prop} {u v : PoleSpec (Dart E)}
  {q : State u v} {K : Kit J L d q} {eligible chosen : Finset J}

def ChainPorts (K : Kit J L d q) (R : RStep D d J) :=
  ∀ j x, K.shape.bundle.model j = .chain x →
    (L (R.wire j)).1 = x.u ∧ (L (R.wire j)).2 = x.v

namespace Valid
variable [DecidableEq E] [DecidableEq J]
  (h : K.Valid R F eligible chosen) (sel : R.Selected Y F)
  (ih : ∀ j, Situated H L F A (R.wire j)) (input : H.Input)
  (hc : chosen ⊆ R.eligible Y q.kind)

include h

theorem frozenPorts (j k) (e : K.shape.bundle.model j = .frozen k) :
    (L (R.wire j)).1 = (K.shape.layout.child k).u ∧
    (L (R.wire j)).2 = (K.shape.layout.child k).v := by
  have src := h.lists.source j
  rw [e] at src
  change (K.data.frozen k).wire = R.wire j at src
  rw [← src]
  exact ⟨(K.data.frozen k).left,(K.data.frozen k).right⟩

theorem lensPorts (j x) (e : K.shape.bundle.model j = .lens x) :
    (L (R.wire j)).1 = x.u ∧ (L (R.wire j)).2 = x.v := by
  have src := h.lists.source j
  rw [e] at src
  obtain ⟨_,_,eq,_,pu,pv⟩ := src
  rw [← eq]
  exact ⟨pu,pv⟩

include sel ih input hc

theorem member (j : J) (z : PartialShape (Y.item j).1)
    (left : z.left = (Y.item j).2.left) (right : z.right = (Y.item j).2.right) :
    (K.shape.bundle.model j).belongs K.shape.layout ⟨_,z⟩ := by
  have src := h.lists.source j
  cases e : K.shape.bundle.model j with
  | frozen k =>
    rw [e] at src
    change (K.data.frozen k).wire = R.wire j at src
    have head := (h.frozen j).mp (by rw [e]; rfl)
    rw [Component.belongs,h.lists.frozen k,src]
    change F (R.wire j) _ z.left z.right
    rw [left,right]
    exact sel.raw j (head.imp_right fun h => ((R.eligible_iff Y q.kind j).mp (hc h)).2.1)
  | chain x =>
    rw [e] at src
    obtain ⟨G,cut,m⟩ := src
    have away : j ∉ R.atPole := by
      intro hit
      have lock := (h.frozen j).mpr (.inl hit)
      rw [e] at lock
      contradiction
    obtain ⟨eq,l,r⟩ := sel.path ih j input away cut m
    exact ⟨eq,left.trans l,right.trans r⟩
  | lens x =>
    rw [e] at src
    obtain ⟨r,m,eq,eb,_⟩ := src
    have cover := (h.lists.lenses r m).1.2
    rw [eq,eb] at cover
    change Lens.Embedding.systems x.graph _ z.left z.right
    rw [left,right]
    exact sel.lens ih input j cover

def pieces (h : K.Valid R F eligible chosen) (sel : R.Selected Y F)
    (ih : ∀ j, Situated H L F A (R.wire j)) (input : H.Input)
    (hc : chosen ⊆ R.eligible Y q.kind) : K.shape.Parts := fun j =>
  { graph := (Y.item j).1
    branch := (Y.item j).2
    member := h.member sel ih input hc j
    regular := (sel.geometry ih j).1
    follows := (sel.geometry ih j).2.1
    connected := (sel.geometry ih j).2.2 }

end Valid
end ConvexOrthogonal.SPQR.Mixed.Kit

