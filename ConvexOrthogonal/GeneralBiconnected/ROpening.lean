import ConvexOrthogonal.GeneralBiconnected.CutSurface
import ConvexOrthogonal.GeneralBiconnected.LensMirrorShape

/-! §2 le:spqr. The two cuts of a rigid skeleton. The first
incidence in a reflected pole rotation is forced by the last
dart of the other boundary walk, even when the poles have
different degrees. -/
namespace ConvexOrthogonal.Plane
open Lens.Mirror Lens.Boundary
variable {E : Type} {G : Plane E} {d : Dart E}

structure Opening (W : Plane E) where
  L : Side E
  R : Side E
  U : List (Dart E)
  V : List (Dart E)
  rest : List (List (Dart E))
  cut : W.outer = R.darts ++ L.darts
  rows : W.vertices = (R.start :: U) :: (L.start :: V) :: rest

namespace Removal
variable (r : G.Removal d)

def front : Opening r.graph :=
  ⟨r.L,r.R,r.ur,r.vr,r.vertices,rfl,rfl⟩

private theorem turn {v z : List (Dart E)} {y : Dart E} (h : After v d z)
    (hy : z.reverse.head? = some y) : CyclicNext v.reverse d y := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨b.reverse,a.reverse,by simp,?_⟩
  rw [List.reverse_append] at hy
  rw [List.head?_append,hy]
  rfl

private theorem pole (hp : G.Partitions) (hf : G.FollowsRotation)
    {l v z : List (Dart E)} {a : Side E}
    (hl : l ∈ G.outer :: G.inner) (hv : v ∈ G.vertices)
    (face : After l d a.darts) (row : After v d z) (ne : z ≠ []) :
    z.reverse = (side a).start :: z.reverse.tail := by
  obtain ⟨x,hx⟩ : ∃ x, a.darts.reverse.head? = some x :=
    ⟨_,List.head?_eq_some_head (by simp [Side.darts])⟩
  obtain ⟨y,hy⟩ : ∃ y, z.reverse.head? = some y :=
    ⟨_,List.head?_eq_some_head (by simpa)⟩
  have step : CyclicNext l x d := by simpa using (turn face hx).reverse
  obtain ⟨w,hw,atW⟩ := hf _ hl _ _ step
  have atV := turn row hy
  have eq := unique hp hw hv (next_mem atW).2 (List.mem_reverse.mp (next_mem atV).1)
  subst w
  have same := Route.next_unique (List.reverse_perm v |>.symm.nodup (nodup hp hv)) atW.reverse atV
  have start : (side a).start = x.twin := by
    have e : (side a).darts.head? = some x.twin := by
      rw [side_darts,walk,← List.map_reverse,List.head?_map,hx]
      rfl
    exact Option.some.inj e
  rw [start,same]
  obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hy
  rw [ht]
  rfl

theorem at_first (hp : G.Partitions) (hf : G.FollowsRotation) :
    (r.R.start :: r.ur).reverse =
      (side r.L).start :: (r.R.start :: r.ur).reverse.tail :=
  pole hp hf (List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self))
    (r.vs.mem_iff.mpr List.mem_cons_self) r.innerCut r.atU (by simp)

theorem at_second (hp : G.Partitions) (hf : G.FollowsRotation) :
    (r.L.start :: r.vr).reverse =
      (side r.R).start :: (r.L.start :: r.vr).reverse.tail :=
  pole hp hf List.mem_cons_self (r.vs.mem_iff.mpr (by simp)) r.outerCut r.atV (by simp)

def back (hp : G.Partitions) (hf : G.FollowsRotation) :
    Opening (Lens.Mirror.graph r.graph) where
  L := side r.R
  R := side r.L
  U := (r.R.start :: r.ur).reverse.tail
  V := (r.L.start :: r.vr).reverse.tail
  rest := r.vertices.map List.reverse
  cut := by simp [Lens.Mirror.graph,graph,side_darts,walk]
  rows := by
    change (r.R.start :: r.ur).reverse :: (r.L.start :: r.vr).reverse ::
      r.vertices.map List.reverse = _
    rw [← r.at_first hp hf,← r.at_second hp hf]

end Removal
end ConvexOrthogonal.Plane
