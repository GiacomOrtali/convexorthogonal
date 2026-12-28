import ConvexOrthogonal.SeriesParallel.Interior
import ConvexOrthogonal.SeriesParallel.Seal
import ConvexOrthogonal.SeriesParallel.CoveredFamily
import ConvexOrthogonal.SeriesParallel.SimpleSeparation

/-! §§4.4–4.5. Soundness of the rotation generated at an arbitrary
real reference edge. We do not require the marked family to be closed
under insertion, even when the goal is optimality over all embeddings. -/
namespace ConvexOrthogonal
open Plane Plane.Removal
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)}

namespace Plane
/-- Use E as the type of actual edges, as in SPQR.Data.q. -/
structure Input (H : Plane E) : Prop where
  part : H.Partitions
  degree : ∀ l ∈ H.vertices, 2 ≤ l.length
  loopless : H.Loopless
  allEdges : ∀ e, e ∈ H.edges

/-- Spherical rotation systems at the given incidences with simple
facial walks. A face can be a digon. No assumption on bend counts. -/
structure Embeds (H G : Plane E) : Prop where
  same : SameVertices H G
  edges : G.edges.Perm H.edges
  part : G.Partitions
  rot : G.FollowsRotation
  conn : G.DartConnected
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  faces : ∀ f ∈ G.outer :: G.inner, G.SimpleFace f
  faceSize : ∀ f ∈ G.outer :: G.inner, 2 ≤ f.length

theorem Input.family (h : Input H) : Family H (Embeds H) where
  part := h.part
  degree := h.degree
  same _ g := g.same
  edges _ g := g.edges
  partitions _ g := g.part
  rotation _ g := g.rot
  loopless _ g := by
    intro l hl x hx ht
    obtain ⟨k,hk,p⟩ := g.same _ hl
    exact h.loopless _ hk _ (p.mem_iff.mp hx) (p.mem_iff.mp ht)
  separate _ g := by
    refine separate_outer g.part g.rot (g.faces _ List.mem_cons_self) ?_
    intro l hl
    obtain ⟨k,hk,p⟩ := g.same _ hl
    rw [p.length_eq]
    exact h.degree _ hk
  euler _ g := g.euler
end Plane

theorem Parallel.Branch.insert_vertices {d : Dart E} {F : Region E}
    (c : Parallel.Branch G) (hp : Region.Interior H F) (hg : F G c.left c.right)
    (hu : PoleAt H d.twin u) (hv : PoleAt H d v)
    (a : c.U.darts.Perm u.inside) (b : c.V.darts.Perm v.inside) :
    SameVertices H (c.insertEdge d) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · obtain ⟨_,k,hk,p⟩ := hu
    rw [Series.Branch.darts,c.startU] at a
    exact ⟨k,hk,(a.cons d.twin).trans p.symm⟩
  rcases List.mem_cons.mp hl with rfl|hl
  · obtain ⟨_,k,hk,p⟩ := hv
    rw [Series.Branch.darts,c.startV] at b
    exact ⟨k,hk,(b.cons d).trans p.symm⟩
  exact hp.branch c hg l hl

theorem Plan.insert_embedding {d : Dart E} {t : Plan E u v}
    (hi : Input H) (edges : (d.1 :: t.edges).Perm H.edges)
    (hp : Region.Interior H t.region) (hu : PoleAt H d.twin u) (hv : PoleAt H d v)
    {p : PartialShape G} {s : State u v}
    (hg : t.region G p.left p.right) (hs : p.HasState s) :
    ∃ K, Embeds H K ∧ ∃ c : Removal K d, SameCut G c.graph ∧ p.left = c.L ∧ p.right = c.R := by
  obtain ⟨child⟩ := Parallel.child_exists hs.2.2.2.1 hs.2.2.2.2 (Region.outside hs t.separate).1
  let c := child.branch
  have a : c.U.darts.Perm u.inside := by rw [show c.U.darts = s.portU.block from child.dartsU]; exact s.portU.block_perm
  have b : c.V.darts.Perm v.inside := by rw [show c.V.darts = s.portV.block from child.dartsV]; exact s.portV.block_perm
  have vertices := c.insert_vertices hp hg hu hv a b
  have labels := (List.Perm.cons d.1 (t.tracks G _ _ hg).1).trans edges
  obtain ⟨part,rot,conn,eul,faces⟩ := valid_of_cut (c.undo d) (c.same d).symm hg
    (edges.symm.nodup hi.part.unique)
  exact ⟨c.insertEdge d,⟨vertices,labels,part,rot,conn,eul,faces,face_length (c.undo d) (c.same d).symm hg⟩,c.undo d,c.same d,rfl,rfl⟩

end ConvexOrthogonal
