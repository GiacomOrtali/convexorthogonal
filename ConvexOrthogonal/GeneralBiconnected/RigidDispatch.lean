import ConvexOrthogonal.GeneralBiconnected.RigidBatch

/-! §5.3. Assemble the two exposed paths and all internal face
lists, including the lenses, from the offers. Vertex slots and
optional inactive padding may be named by a physical construction. -/
namespace ConvexOrthogonal.SPQR.RStep
open Mixed Oracle Prescriptions
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {t : PairType}
  {u v : PoleSpec (Dart E)} {q : State u v}

structure Slots (S : Type) where
  vertices : List (List S)
  prescription : S → Source
  padding : List (List S) := []

namespace Batch
variable [DecidableEq J] (M : R.Batch X ns all t S) (C : Finset J) (V' : Slots S)

noncomputable def layout : Oracle.Layout S (R.FrozenKey C) E where
  child := M.child C
  keys := M.keys C
  vertices := V'.vertices
  paid := R.order.keys.flatMap (fun j => (M.model C j).paid)
  prescription := V'.prescription
  left := (M.bundle C).sites.path R.order.paths.l R.order.paths.ls
  right := (M.bundle C).sites.path R.order.paths.r R.order.paths.rs
  inner := R.order.inner.map (M.bundle C).sites.cycle ++
    R.order.keys.flatMap (fun j => (M.model C j).extra)
  inactive := V'.padding.map (List.map Sum.inl)
  lensFees := []

noncomputable def wiring : Wiring (M.bundle C) (M.layout C V') where
  paths := R.order.paths
  vertices := R.order.rotations
  inner := R.order.inner
  atVertices := R.planar.vertices
  onWalks := R.planar.walks
  euler := R.planar.euler
  left := rfl
  right := rfl
  faces _ h := List.mem_append_left _ (List.mem_map_of_mem h)

noncomputable def shape : Template J E :=
  ⟨S,R.FrozenKey C,inferInstance,M.layout C V',M.bundle C,M.wiring C V'⟩

noncomputable def front : (M.wiring C V').Front where
  U := R.order.U
  V := R.order.V
  rest := R.order.vertices
  atU x m := by
    have a : x.1 ∈ R.atPole := List.mem_map.mpr ⟨x,List.mem_append_left _ m,rfl⟩
    exact ⟨⟨x.1,.inl a⟩,(M.frozen _ _ _).mpr rfl⟩
  atV x m := by
    have a : x.1 ∈ R.atPole := List.mem_map.mpr ⟨x,List.mem_append_right _ m,rfl⟩
    exact ⟨⟨x.1,.inl a⟩,(M.frozen _ _ _).mpr rfl⟩
  eq := rfl

theorem role_eq (j : J) : (M.model C j).role (M.layout C V') = R.role t j := by
  unfold model
  split
  · rfl
  cases M.offer j with
  | chain _ _ _ h => exact h
  | lens _ _ _ h => exact h

theorem tagged (P : R.Batch X ns all q.kind S) : (P.wiring C V').Tagged q :=
  R.tagged _ rfl rfl (P.role_eq C V')

theorem coversFaces : (M.wiring C V').CoversFaces := List.Perm.refl _

end Batch
end ConvexOrthogonal.SPQR.RStep
