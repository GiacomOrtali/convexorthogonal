import ConvexOrthogonal.GeneralBiconnected.ContextReadback

/-! §4 le:21(b). Substitution into an ambient assignment. The sector
at a block entrance is taken from the ambient shape. No artificial
completion of the pole sectors is needed. The exterior assignments
are preserved pointwise as well as in total cost. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {T : Skeleton S} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}

def Unaffected (S : Seam J E) (k : J) (p z : Shape E) : Prop :=
  (∀ e ∈ S.edges, e ∉ (S.item k).1.edges → z.bends e = p.bends e) ∧
  (∀ d : Dart E, d.1 ∈ S.edges → d.1 ∉ (S.item k).1.edges → z.sector d = p.sector d)

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J] [DecidableEq E]

theorem unchanged (h : Replacement S k x s) :
    Unaffected S k S.shape h.put.shape := by
  have away {i} (m : i ∈ S.edges) (out : i ∉ (S.item k).1.edges) : S.owner i ≠ k := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp m
    rw [S.home j _ hj]
    rintro rfl
    exact out hj
  have owner : h.put.owner = S.owner := rfl
  constructor
  · intro e m out
    exact congrArg (fun z : Item E => z.2.shape.bends e) (h.keep (away m out))
  intro d m out
  dsimp only [shape]
  rw [owner,h.keep (away m out)]
  rfl

variable (all : ∀ j, j ∈ S.keys)
    (orders : ∀ j, (S.item j).1.FollowsRotation)
    (rot : x.1.FollowsRotation)
include all orders rot

theorem le_21_partial_read {p : PartialShape T.graph}
    (olds : ∀ j, SPQR.Inherits ⟨T.graph,p⟩ (S.item j))
    (l : p.left = S.left T.paths) (r : p.right = S.right T.paths) (state : p.HasState q)
    (ambient : T.graph.FollowsRotation) (connected : T.graph.DartConnected)
    (faces : T.graph.RegularBoundary p.left p.right) :
    let G := ((h.readback p.shape).fill (T.readback p.shape)).graph
    ∃ z : PartialShape G,
      z.HasState q ∧ Unaffected S k p.shape z.shape ∧
      SameVertices T.graph G ∧ G.edges.Perm T.graph.edges ∧
      G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary z.left z.right ∧
      G.cost z.shape = T.graph.cost p.shape + Item.cost x - Item.cost (S.item k) := by
  have reads := readback_partial (T:=T) olds l r state
  obtain ⟨z,e,st,rest⟩ := (h.readback p.shape).le_21_partial_order
    all orders rot reads ambient connected faces
  refine ⟨z,st,?_,rest⟩
  have same := (h.readback p.shape).unchanged
  rw [← reads.shape,← e] at same
  exact same

theorem le_21_complete_read {H : Plane E} (g : H.Input) (orig : H.Embeds T.graph)
    (outside : ∃ e ∈ H.edges, e ∉ (S.item k).1.edges)
    {p : Shape E} (old : T.graph.Convex p)
    (bends : ∀ j, ∀ e ∈ (S.item j).1.edges, (S.item j).2.shape.bends e = p.bends e)
    (turns : ∀ j, ∀ d : Dart E, d.1 ∈ (S.item j).1.edges →
      d ≠ (S.item j).2.left.start → d ≠ (S.item j).2.right.start →
      (S.item j).2.shape.sector d = p.sector d) :
    let G := ((h.readback p).fill (T.readback p)).graph
    let z := (h.readback p).put.shape
    Embeds H G ∧ G.Convex z ∧ Unaffected S k p z ∧
      G.cost z = T.graph.cost p + Item.cost x - Item.cost (S.item k) := by
  have read := readback_shape (S:=S) (p:=p)
    (fun e => bends _ e (Skeleton.owner_edge g orig e))
    (fun d => turns _ d (Skeleton.owner_edge g orig d.1))
  have valid : (T.readback p).graph.Convex (S.readback p).shape := by rw [read]; exact old
  have many := Skeleton.two_pieces (T:=T) orig h.used outside
  obtain ⟨emb,ok,cost⟩ := (h.readback p).le_21_complete_order
    (T:=T.readback p) all orders rot g.loopless many orig valid
  have same := (h.readback p).unchanged
  rw [read] at cost same
  exact ⟨emb,ok,same,cost⟩

end Replacement
end ConvexOrthogonal.Oracle.Seam
