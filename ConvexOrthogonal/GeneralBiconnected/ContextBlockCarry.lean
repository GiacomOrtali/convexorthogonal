import ConvexOrthogonal.GeneralBiconnected.ContextPieces
import ConvexOrthogonal.GeneralBiconnected.ContextPackedRows

/-! §4.1 le:21(b). A piece carried by the ambient faces has
contiguous pole blocks. Every other vertex is an entire star. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E : Type} {G B : Plane E} {s : Shape E}
    (D : Drawing G s) (b : Parallel.Branch B)

theorem Drawing.single_path (D : Drawing G s) (x : Dart E) : G.ContainsPath [x] := by
  obtain ⟨l,m,i⟩ := List.mem_flatten.mp (D.part.walks.mem_iff.mpr
    ((mem_darts x _).mpr (D.complete _)))
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp i
  exact ⟨_,m,a ++ x :: c,[],by simp,a,c,by simp⟩

namespace Disk
variable (car : G.Carried B b.left b.right) (f : B.FollowsRotation)

include D car f in
theorem blocks :
    (∃ t ∈ G.vertices, CyclicFactor b.U.darts t) ∧
    (∃ t ∈ G.vertices, CyclicFactor b.V.darts t) := by
  have cut : B.outer = b.right.darts ++ b.left.darts := by
    rw [b.U.cut,b.leftU,b.rightU]
  have pull (a : Series.Branch B)
      (hl : b.left.start ∉ a.tail) (hr : b.right.start ∉ a.tail) :
      ∃ t ∈ G.vertices, CyclicFactor a.darts t := by
    have rot : (a.before ++ a.after).IsRotated (a.d :: a.tail) := by
      rw [← a.block]; exact List.isRotated_append
    exact car.block D.order D.part a.partition f cut (a.split.mem_iff.mpr List.mem_cons_self)
      rot ((mem_darts _ _).mpr (D.complete _)) hl hr
  constructor
  · apply pull
    · exact fun h => b.outside (List.mem_cons_of_mem _ h)
    · rw [← b.startU]
      exact fun h => (b.U.tail_fact h).2 rfl
  · apply pull
    · rw [← b.startV]
      exact fun h => (b.V.tail_fact h).2 rfl
    · rw [← b.startU]
      exact fun h => b.disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ h) rfl

include D car f in
theorem whole {l} (m : l ∈ b.others) (ne : l ≠ []) :
    ∃ t ∈ G.vertices, l.IsRotated t := by
  obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
  have cut : B.outer = b.right.darts ++ b.left.darts := by
    rw [b.U.cut,b.leftU,b.rightU]
  have mb : x :: ys ∈ B.vertices := b.U.split.mem_iff.mpr (List.mem_cons_of_mem _
    (b.split.mem_iff.mpr (List.mem_cons_of_mem _ m)))
  have diff {z} (mz : z ∈ x :: ys) : z ≠ b.left.start ∧ z ≠ b.right.start := by
    rw [← b.startV,← b.startU]
    exact (b.other m mz).symm
  obtain ⟨t,mt,sub⟩ := car.block D.order D.part b.U.partition f cut mb (.refl _)
    ((mem_darts _ _).mpr (D.complete _))
    (fun h => (diff (List.mem_cons_of_mem _ h)).1 rfl)
    (fun h => (diff (List.mem_cons_of_mem _ h)).2 rfl)
  have carry (i j) (step : CyclicNext t i j) (hi : i ∈ x :: ys) : j ∈ x :: ys := by
    obtain ⟨k,hk,h⟩ := Route.next_exists hi
    obtain ⟨v,mv,e⟩ := car.transfer D.order b.U.partition f cut mb h (diff hk).1 (diff hk).2
    rwa [Route.across_blocks (D.part.vertices.symm.nodup (darts_nodup _ D.part.unique))
      mt mv step e]
  have all := Route.close_next (· ∈ x :: ys) carry (sub.subset List.mem_cons_self)
    (List.mem_cons_self (a := x) (l := ys))
  have r := sub.retained (fun _ => true) (Lens.Boundary.nodup D.part mt)
    (fun _ _ => rfl) (fun i h _ => all i h)
  exact ⟨_,mt,by simpa using r⟩

end Disk
end ConvexOrthogonal.Oracle.Seam
