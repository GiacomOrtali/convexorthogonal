import ConvexOrthogonal.GeneralBiconnected.ContextWhole

/-! §4 le:21(b). The enclosing embedding and the local rotations of
the original pieces determine the contracted context. No simplicity,
connectivity or order condition on the contracted skeleton is an
input to either statement. -/
namespace ConvexOrthogonal.Oracle.Seam.Replacement
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {T : Skeleton S} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}
    (h : Replacement S k x s) [DecidableEq J] [DecidableEq E]
    (all : ∀ j, j ∈ S.keys)
    (orders : ∀ j, (S.item j).1.FollowsRotation)
    (rot : x.1.FollowsRotation)
include all orders rot

theorem le_21_partial_order {p : PartialShape T.graph} (old : Reads T p q)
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
  have simple := T.contract_open_any between connected faces
  have prev : S.Regular := fun j => T.regular_open between (all j) simple.inside.vertex faces
  have links (j) := T.piece_connected (all j) (orders j) connected
  exact h.le_21_partial (T.contract ambient connected prev orders links)
    rot (h.fixed.connected (links k)) simple old

theorem le_21_complete_order {H : Plane E} (loopless : H.Loopless) (many : 2 ≤ S.keys.length)
    (orig : Embeds H T.graph) (old : T.graph.Convex S.shape) :
    let G := (h.fill T).graph
    Embeds H G ∧ G.Convex h.put.shape ∧
      G.cost h.put.shape = T.graph.cost S.shape + Item.cost x - Item.cost (S.item k) := by
  have links (j) := T.piece_connected (all j) (orders j) orig.conn
  exact h.le_21_of_complete all many orders links rot (h.fixed.connected (links k)) loopless orig old

end ConvexOrthogonal.Oracle.Seam.Replacement
