import ConvexOrthogonal.GeneralBiconnected.RigidPrint

/-! §5.3. Materialize all the stars of a symbolic oracle. The only
extra degree condition on the cut order is that every skeleton vertex,
including the two terminals, still has at least two incidences.
No installed-slot hypothesis remains for these names. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle Oracle.Wiring
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {u v : PoleSpec (Dart E)}
  {t : PairType} [DecidableEq J]

namespace RStep.Batch

def Named (M : R.Batch X ns all t (Position J)) :=
  M.before = Position.join ∧ ∀ j, match M.offer j with
  | .chain x .. => x.cells = Position.chain j
  | .lens x .. => x.cells = LensCells.fromPorts (Position.lens j) x.u x.v

theorem Named.symbolic {M : R.Batch X ns all t (Position J)} (n : M.Named)
    (C : Finset J) : (M.bundle C).Symbolic := by
  refine ⟨n.1,fun j => ?_⟩
  change Component.LocalNames _ (M.model C j)
  have e := n.2 j
  unfold model
  split
  · trivial
  generalize M.offer j = a at e ⊢
  cases a <;> exact e

variable (q : State u v) (M : R.Batch X ns all q.kind (Position J)) (C : Finset J)

noncomputable def depth (x : J × Bank) : Nat :=
  let A := M.layout C ⟨[],Position.source q,[]⟩
  ((M.model C x.1).tailKeys A (initial A) x.2).length

noncomputable def symbolicSlots : RStep.Slots (Position J) where
  prescription := Position.source q
  vertices := (M.bundle C).printed (M.depth q C) q
    R.order.first R.order.second R.order.vertices

theorem installed (names : M.Named) (sizes : ∀ xs ∈ R.order.rotations, 2 ≤ xs.length) :
    M.Installed (q:=q) C (M.symbolicSlots q C) := by
  let V := M.symbolicSlots q C
  let F := M.front C V
  have sym := names.symbolic C
  have len : ∀ xs ∈ (M.wiring C V).vertices, 2 ≤ xs.length := sizes
  have nd : (M.bundle C).keys.Nodup := R.order.nodup
  refine ⟨Wiring.Front.full_print (M.depth q C) sym nd len rfl rfl ?_,
    F.printed_unique (M.depth q C) q sym nd,
    F.printed_degree (M.depth q C) q len,?_,rfl⟩
  · intro x
    unfold depth
    change ((M.model C x.1).tailKeys _ _ x.2).length =
      ((M.model C x.1).tailKeys _ _ x.2).length
    cases M.model C x.1 <;> cases x.2 <;> rfl
  intro j
  exact (sym.localNames j).stocked (q:=q) rfl

end RStep.Batch

namespace Mirrors

def Long (m : Mirrors D d J) : Prop :=
  ∀ b, ∀ xs ∈ (m.chosen b).order.rotations, 2 ≤ xs.length

theorem feasible_symbolic [DecidableEq E] (m : Mirrors D d J) (M : m.Offers X ns all (Position J))
    (lengths : m.Long) (names : ∀ t b, (M t b).Named)
    (H : Plane E) (marks : Direction D.tree → E → Bool) (u v : PoleSpec (Dart E)) :
    m.Feasible M H marks u v := by
  intro q _ b _ C _
  exact ⟨_,(M q.kind b).installed q C (names _ b) (lengths b)⟩

end Mirrors
end ConvexOrthogonal.SPQR
