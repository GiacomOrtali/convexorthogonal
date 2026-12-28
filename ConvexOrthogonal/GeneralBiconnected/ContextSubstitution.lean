import ConvexOrthogonal.GeneralBiconnected.ContextSimple
import ConvexOrthogonal.GeneralBiconnected.ContextComplete
import ConvexOrthogonal.SeriesParallel.EmbeddingInput

/-! §4 le:21(b). Both cases of substitution on a combinatorial
context. For the partial case the augmented paths, rather than the
full outer walk, must be simple. The incidence tests are entirely
on the skeleton before the slot is filled. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {T : Skeleton S} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}

structure OpenSimple (rs fs : List (List (J × Bank))) (p : Routes J) : Prop where
  inside : Simple rs fs
  left : Distinct (p.l :: p.ls)
  right : Distinct (p.r :: p.rs)
  leftEnd : MeetsOnce rs (p.r :: p.l :: p.ls)
  rightEnd : MeetsOnce rs (p.l :: p.r :: p.rs)

theorem Embedded.inner (g : Embedded T) (simple : Simple T.vertices T.inner) :
    ∀ l ∈ T.graph.inner, T.graph.SimpleFace l := by
  intro l m
  rcases List.mem_append.mp m with a | b
  · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp a
    exact T.marked_walk g.regular [] ys (simple.face _ hy)
      (fun r hr => simple.meet r hr ys hy)
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp b
  exact T.inside_face g.regular simple.vertex hj

theorem Embedded.open_simple (g : Embedded T) (f : OpenSimple T.vertices T.inner T.paths) :
    T.graph.RegularBoundary (S.left T.paths) (S.right T.paths) :=
  ⟨g.inner f.inside,
    T.marked_walk g.regular [T.paths.r] _ f.left f.leftEnd,
    T.marked_walk g.regular [T.paths.l] _ f.right f.rightEnd⟩

theorem Embedded.closed_simple (g : Embedded T)
    (f : Simple T.vertices (T.paths.outer :: T.inner)) :
    ∀ l ∈ T.graph.outer :: T.graph.inner, T.graph.SimpleFace l := by
  intro l m
  rcases List.mem_cons.mp m with rfl | m
  · exact T.marked_walk g.regular [] _ (f.face _ List.mem_cons_self)
      (fun r hr => f.meet r hr _ List.mem_cons_self)
  exact g.inner ⟨f.vertex,fun _ e => f.face _ (List.mem_cons_of_mem _ e),
    fun _ e _ h => f.meet _ e _ (List.mem_cons_of_mem _ h)⟩ _ m

private theorem digon {G : Plane E} (s : Shape E) (g : G.Convex s)
    (r : G.FollowsRotation) (no : G.Loopless) (l) (m : l ∈ G.outer :: G.inner) :
    2 ≤ l.length := by
  cases l with
  | nil =>
    rcases List.mem_cons.mp m with eq | mem
    · have h := (g.2 (.O,G.outer) List.mem_cons_self).1
      change rot (s.boundary G.outer) = -4 at h
      rw [← eq] at h
      change (0 : Int) = -4 at h
      omega
    · have h := (g.2 (.I,[]) (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))).1
      change (0 : Int) = 4 at h
      omega
  | cons d l =>
    cases l with
    | nil => exact (After.nonempty_face r no m (d:=d) (xs:=[]) ⟨[],[],rfl,rfl⟩ rfl).elim
    | cons => simp

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J] [DecidableEq E]
    (g : Embedded T) (rot : x.1.FollowsRotation) (conn : x.1.DartConnected)
include g rot conn

theorem le_21_partial (f : OpenSimple T.vertices T.inner T.paths)
    {p : PartialShape T.graph} (old : Reads T p q) :
    let G := (h.fill T).graph
    ∃ z : PartialShape G,
      z.shape = h.put.shape ∧ z.HasState q ∧
      SameVertices T.graph G ∧ G.edges.Perm T.graph.edges ∧
      G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary z.left z.right ∧
      G.cost z.shape = T.graph.cost p.shape + Item.cost x - Item.cost (S.item k) := by
  have topo := h.plane g rot conn
  obtain ⟨z,m,c⟩ := h.partial_result old
  exact ⟨z,m.shape,m.state,h.vertices T,h.edges T,topo.plane.2.1,topo.plane.2.2.1,
    by rw [m.left,m.right]; exact topo.open_simple f,c⟩

theorem le_21_complete {H : Plane E} (loopless : H.Loopless)
    (f : Simple T.vertices (T.paths.outer :: T.inner))
    (orig : Embeds H T.graph) (old : T.graph.Convex S.shape) :
    let G := (h.fill T).graph
    Embeds H G ∧ G.Convex h.put.shape ∧
      G.cost h.put.shape = T.graph.cost S.shape + Item.cost x - Item.cost (S.item k) := by
  have topo := h.plane g rot conn
  obtain ⟨parts,order,joined,euler⟩ := topo.plane
  have same : SameVertices H (h.fill T).graph := by
    intro l m
    obtain ⟨w,hw,p⟩ := h.vertices T l m
    obtain ⟨v,hv,t⟩ := orig.same w hw
    exact ⟨v,hv,p.trans t⟩
  have no : (h.fill T).graph.Loopless := by
    intro l m d hd ht
    obtain ⟨w,hw,p⟩ := same l m
    exact loopless w hw d (p.mem_iff.mp hd) (p.mem_iff.mp ht)
  obtain ⟨co,cost⟩ := h.complete_result old
  exact ⟨⟨same,(h.edges T).trans orig.edges,parts,order,joined,euler,topo.closed_simple f,
    digon _ co order no⟩,co,cost⟩

end Replacement
end ConvexOrthogonal.Oracle.Seam
