import ConvexOrthogonal.GeneralBiconnected.LensCoverage
import ConvexOrthogonal.SeriesParallel.EmbeddingInput
import ConvexOrthogonal.SeriesParallel.PlanBranch

/-! §2 de:5, §4.1 de:19. Equivalence of the regular-boundary
condition and an extension with a new reference edge and simple
facial cycles. A label unused by the expansion suffices. -/
namespace ConvexOrthogonal.Region
open Plane
variable {E : Type} {G : Plane E} {l r : Side E}
    {u v : PoleSpec (Dart E)} {d : Dart E}

/-- A spherical embedding with a distinguished occurrence of d on
its outer walk. Removing that occurrence and its twin recovers the
marked walks and all the rotations of the given expansion. -/
def Extends (G : Plane E) (l r : Side E) (d : Dart E) : Prop :=
  ∃ (B : Plane E) (k : Removal B d),
    d ∈ B.outer ∧ SameCut G k.graph ∧ l = k.L ∧ r = k.R ∧
    B.Partitions ∧ B.FollowsRotation ∧ B.DartConnected ∧
    B.vertices.length + B.inner.length = B.edges.length + 1 ∧
    (∀ a ∈ B.outer :: B.inner, a ≠ []) ∧
    (∀ a ∈ B.outer :: B.inner, B.SimpleFace a)

theorem Marking.extend (m : Marking G l r u v) (fresh : d.1 ∉ G.edges)
    (rot : G.FollowsRotation) (conn : G.DartConnected)
    (reg : G.RegularBoundary l r) :
    Extends G l r d := by
  obtain ⟨c,rfl,rfl⟩ := Plane.branch_exists m.parts m.euler m.cut reg
  let k := c.undo d
  have p := k.insert_partitions (c.undo_partition d) fresh
  have same := c.same d
  refine ⟨_,k,k.outerCut.mem,same,rfl,rfl,p,(k.rotation_iff p).mpr (same.follows rot),
    k.insert_connected same.target (same.connected conn),k.insert_euler (same.euler m.euler),
    ?_,(k.simple_faces_iff p).mpr (same.regular reg)⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.ne_nil_of_mem k.outerCut.mem
  rcases List.mem_cons.mp (k.fs.mem_iff.mp ha) with rfl | ha
  · exact List.ne_nil_of_mem k.innerCut.mem
  exact m.nonempty _ ha

theorem Extends.restrict (h : Extends G l r d) :
    G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary l r := by
  obtain ⟨B,k,_,same,rfl,rfl,p,rot,conn,_,_,faces⟩ := h
  exact ⟨same.symm.follows ((k.rotation_iff p).mp rot),
    same.symm.connected ((k.connected_iff p rot).mp conn),
    same.symm.regular ((k.simple_faces_iff p).mp faces)⟩

theorem Marking.regular_iff (m : Marking G l r u v) (fresh : d.1 ∉ G.edges) :
    Extends G l r d ↔ G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary l r :=
  ⟨Extends.restrict,fun h => m.extend fresh h.1 h.2.1 h.2.2⟩

end ConvexOrthogonal.Region
