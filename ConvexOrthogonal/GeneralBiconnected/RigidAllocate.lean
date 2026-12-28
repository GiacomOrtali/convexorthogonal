import ConvexOrthogonal.GeneralBiconnected.RigidDispatch
import ConvexOrthogonal.GeneralBiconnected.RigidAligned

/-! §5.3. The remaining conditions on the vertex allocation concern
the slot names, the indices of paid turns and the prescriptions.
There are no quantifiers over child states or angular readings. -/
namespace ConvexOrthogonal.SPQR.RStep.Batch
open Mixed Oracle Prescriptions
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {u v : PoleSpec (Dart E)} {q : State u v}
  [DecidableEq J] {M : R.Batch X ns all q.kind S} {C : Finset J} {V' : Slots S}

structure Allocation (M : R.Batch X ns all q.kind S) (C : Finset J)
    (V' : Slots S) : Prop where
  vertices : V'.vertices.flatten.Nodup
  degree : ∀ l ∈ V'.vertices, 2 ≤ l.length
  paid : (M.layout C V').paid.Nodup
  charged : ∀ z ∈ (M.layout C V').paid, [z.1,z.2] ∈ V'.vertices ∧
    (V'.prescription z.1).offset = 0 ∧ (V'.prescription z.2).offset = 0
  corners : (((M.layout C V').rows q).flatMap Prod.snd).Perm (M.layout C V').inventory
  gadgets : ∀ t ∈ (M.bundle C).cells, V'.prescription t = .free ∨
    ∃ c : LensCells S, c.Located (M.layout C V') ∧ t ∈ c.inner ∧
      V'.prescription t = .prescribed (some .T)
  inactive : ∀ l ∈ V'.padding, ∀ t ∈ l, V'.prescription t = .prescribed none ∧
    t ∉ (M.wiring C V').joins.map M.before

namespace Allocation
variable (a : M.Allocation C V') (small : q.ThreeCapState)

include a small in
theorem indexed : (M.layout C V').Indexed q := by
  refine ⟨M.nodupKeys C,M.allKeys C,a.vertices,a.degree,a.paid,a.charged,a.corners,
    (M.bundle C).sites.nonempty _ _,(M.bundle C).sites.nonempty _ _,
    (M.tagged C V').typed (M.coversFaces _ _) ?_,small⟩
  intro l m k b
  obtain ⟨ds,_,rfl⟩ := List.mem_map.mp m
  simp

noncomputable def prepared : (M.shape C V').Prepared L d q where
  rows := a.indexed small
  faces := M.coversFaces _ _
  paid := .refl _
  frozen := M.link C
  lenses := M.lenses C
  source _ m := (M.lensAt _ _ m).2.2
  gadgets := a.gadgets
  inactive l m x h := by
    obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨t,rfl,a.inactive ds hd t ht⟩

noncomputable def kit [DecidableEq S] : Kit J L d q :=
  ⟨M.shape C V',inferInstanceAs (DecidableEq S),a.prepared small,M.front _ _⟩

include a small

theorem sources (j : J) : (a.prepared small).childOf R (X.regions ns all) j (M.model C j) := by
  cases e : M.model C j with
  | frozen k => exact congrArg R.wire ((M.frozen C j k).mp e)
  | chain x => exact (M.chain _ _ _ e).2.2
  | lens x => exact (M.lens _ _ _ e).2

theorem supplied [DecidableEq S] (plan : (M.front C V').VertexPlan q) :
    (a.kit small).Supplied R X ns all C := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,a.sources small,
    fun r m => (M.lensAt _ r m).1,fun r m => (M.lensAt _ r m).2.1,M.owns,
    List.Perm.refl _,⟨List.Perm.of_eq (M.requests _),?_⟩,M.tagged C V',?_,plan,M.locked C⟩
  · intro j x e
    exact (M.lens C j x e).1
  intro j x e
  have proof := M.chain C j x e
  exact ⟨proof.1,proof.2.1⟩

end Allocation
end ConvexOrthogonal.SPQR.RStep.Batch
