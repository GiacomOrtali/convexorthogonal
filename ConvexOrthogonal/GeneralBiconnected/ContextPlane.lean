import ConvexOrthogonal.GeneralBiconnected.ContextAngles
import ConvexOrthogonal.SeriesParallel.ClosurePoles

/-! §4 le:21(b). Substitution does not change the underlying
graph. The ordered skeleton still supplies the successor rule,
the dart partitions, connectivity and Euler's equality. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {k : J} {x : Item E}
    {u v : PoleSpec (Dart E)} {s : State u v} {T : Skeleton S}

structure Embedded (T : Skeleton S) : Prop where
  ordered : Ordered T.vertices (T.paths.outer :: T.inner)
  connected : ∀ i ∈ S.keys, ∀ j ∈ S.keys, Relation.EqvGen T.Contacts i j
  regular : S.Regular
  rotations : ∀ j, (S.item j).1.FollowsRotation
  joined : ∀ j, (S.item j).1.DartConnected

theorem Embedded.plane (g : Embedded T) :
    T.graph.Partitions ∧ T.graph.FollowsRotation ∧ T.graph.DartConnected ∧
    T.graph.vertices.length + T.graph.inner.length = T.graph.edges.length + 1 :=
  ⟨T.partitions,T.follows g.ordered g.rotations,T.connected (fun i _ => g.joined i)
    g.connected,T.euler_graph⟩

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J]

theorem plane (g : Embedded T) (rot : x.1.FollowsRotation) (conn : x.1.DartConnected) :
    Embedded (h.fill T) :=
  ⟨g.ordered,g.connected,h.embedded g.regular,
    fun j => h.at_each j (fun z => z.1.FollowsRotation) g.rotations rot,
    fun j => h.at_each j (fun z => z.1.DartConnected) g.joined conn⟩

theorem edges (T : Skeleton S) : (h.fill T).graph.edges.Perm T.graph.edges := by
  change (S.keys.flatMap (fun j => (h.put.item j).1.edges)).Perm
    (S.keys.flatMap (fun j => (S.item j).1.edges))
  generalize S.keys = ls
  induction ls with
  | nil => exact .nil
  | cons j js ih => exact (h.same j).1.append ih

private theorem matching {A : Type} {ys zs : List (List A)} (e : List.Forall₂ List.Perm ys zs)
    {w} (m : w ∈ ys) : ∃ t ∈ zs, w.Perm t := by
  induction e with
  | nil => contradiction
  | cons g _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,g⟩
    obtain ⟨t,a,b⟩ := ih m
    exact ⟨t,List.mem_cons_of_mem _ a,b⟩

private theorem avoids (T : Skeleton S) {j : J} {ds} (m : ds ∈ ((h.fill T).branch j).others)
    {w} (mem : w ∈ (S.item j).1.vertices) (perm : ds.Perm w) :
    w ∈ (T.branch j).others := by
  obtain ⟨_,nr,nl⟩ := (h.fill T).hidden m
  rcases List.mem_cons.mp ((T.branch j).U.split.mem_iff.mp mem) with rfl | g
  · have eq : (h.put.item j).2.right.start = (T.branch j).U.d :=
      (h.starts (j,.right)).trans (T.first (j,.right)).symm
    exfalso
    apply nr
    rw [eq]
    exact perm.mem_iff.mpr (List.perm_append_comm.mem_iff.mp
      (by rw [(T.branch j).U.block]; exact List.mem_cons_self))
  rcases List.mem_cons.mp ((T.branch j).split.mem_iff.mp g) with rfl | f
  · have eq : (h.put.item j).2.left.start = (T.branch j).V.d :=
      (h.starts (j,.left)).trans (T.first (j,.left)).symm
    exfalso
    apply nl
    rw [eq]
    exact perm.mem_iff.mpr (List.perm_append_comm.mem_iff.mp
      (by rw [(T.branch j).V.block]; exact List.mem_cons_self))
  exact f

theorem vertices (T : Skeleton S) : SameVertices T.graph (h.fill T).graph := by
  intro l m
  rcases List.mem_append.mp m with a | b
  · obtain ⟨ys,my,rfl⟩ := List.mem_map.mp a
    rw [h.blocks]
    exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem my),.refl _⟩
  obtain ⟨j,mj,hj⟩ := List.mem_flatMap.mp b
  obtain ⟨_,p,e⟩ := (h.same j).2
  obtain ⟨w,mem,perm⟩ := matching e (p.mem_iff.mp ((h.fill T).hidden hj).1)
  exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,mj,h.avoids T hj mem perm⟩),perm⟩

end Replacement
end ConvexOrthogonal.Oracle.Seam
