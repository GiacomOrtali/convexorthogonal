import ConvexOrthogonal.GeneralBiconnected.OracleWiring

/-! §5.3, the cut direction. State the incidence data read from a
real representation at a fixed rigid skeleton. The shape and angle
equalities concern only the geometric decomposition into its children,
before replacing any chain or lens by a gadget. -/

namespace ConvexOrthogonal.Oracle.Wiring
open PartialShape Seam
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {u v : PoleSpec (Dart E)} [DecidableEq J] [DecidableEq E]

structure Readout (W : Wiring B A) (q : State u v) (T : S.Skeleton) (i : Item E) : Prop where
  shape : S.shape = i.2.shape
  left : S.left W.paths = i.2.left
  right : S.right W.paths = i.2.right
  edges : S.edges.Perm i.1.edges
  inner : ∀ xs ∈ W.inner, S.walk xs ∈ i.1.inner
  expand : W.Expands T
  vertices : ∀ xs ∈ T.vertices,
    (xs.flatMap T.block).map i.2.angle = xs.flatMap (T.values q) ∧
    xs.flatMap T.block ∈ i.1.vertices
  items : ∀ j, (B.model j).Installed A (S.item j) ∧ Small (S.item j)
  keys : S.keys = B.keys
  owner : S.owner = B.owner

end ConvexOrthogonal.Oracle.Wiring
