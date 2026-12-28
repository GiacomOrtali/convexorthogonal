import ConvexOrthogonal.GeneralBiconnected.ContextRegular

/-! §4 le:21(b). Substitution from the actual embedding of the
enclosing representation. The skeleton specifies the incidence
decomposition only. Its order, connections, simplicity and all the
boundary simplicity tests for the original children are derived.
The case with another piece covers a proper context. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {T : Skeleton S} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J] [DecidableEq E]
    (all : ∀ j, j ∈ S.keys) (many : 2 ≤ S.keys.length)
    (orders : ∀ j, (S.item j).1.FollowsRotation)
    (links : ∀ j, (S.item j).1.DartConnected)
    (rot : x.1.FollowsRotation) (conn : x.1.DartConnected)
include all many orders links rot conn

theorem le_21_of_partial {p : PartialShape T.graph} (old : Reads T p q)
    (ambient : T.graph.FollowsRotation) (connected : T.graph.DartConnected)
    (faces : T.graph.RegularBoundary p.left p.right) :
    let G := (h.fill T).graph
    ∃ z : PartialShape G,
      z.shape = h.put.shape ∧ z.HasState q ∧
      SameVertices T.graph G ∧ G.edges.Perm T.graph.edges ∧
      G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary z.left z.right ∧
      G.cost z.shape = T.graph.cost p.shape + Item.cost x - Item.cost (S.item k) := by
  rw [old.left,old.right] at faces
  have between := T.contract_order ambient orders
  have simple := T.contract_open between connected many faces
  have prev : S.Regular := fun j => T.regular_open between (all j) simple.inside.vertex faces
  exact h.le_21_partial (T.contract ambient connected prev orders links) rot conn simple old

theorem le_21_of_complete {H : Plane E} (loopless : H.Loopless)
    (orig : Embeds H T.graph) (old : T.graph.Convex S.shape) :
    let G := (h.fill T).graph
    Embeds H G ∧ G.Convex h.put.shape ∧
      G.cost h.put.shape = T.graph.cost S.shape + Item.cost x - Item.cost (S.item k) := by
  have between := T.contract_order orig.rot orders
  have simple := T.contract_closed between orig.conn many orig.faces
  have prev : S.Regular := fun j => T.regular_closed between (all j) simple.vertex orig.faces
  exact h.le_21_complete (T.contract orig.rot orig.conn prev orders links)
    rot conn loopless simple orig old

end Replacement
end ConvexOrthogonal.Oracle.Seam
