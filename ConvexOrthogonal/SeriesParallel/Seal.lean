import ConvexOrthogonal.SeriesParallel.Coverage

/-! §§4.1 and 4.5 le:27. Put a real edge into a specified marked
expansion. Removing it recovers the original plane up to choices of
ordering of vertices and initial positions on their cycles. -/
namespace ConvexOrthogonal.Parallel.Branch
open Plane
variable {E : Type} {H : Plane E} (c : Branch H) (d : Dart E)

def insertEdge : Plane E where
  edges := d.1 :: H.edges
  vertices := (d.twin :: c.right.start :: c.U.tail) ::
    (d :: c.left.start :: c.V.tail) :: c.others
  inner := (d.twin :: c.left.darts) :: H.inner
  outer := d :: c.right.darts

private theorem after (x : Dart E) (l : List (Dart E)) : After (x :: l) x l :=
  ⟨[],l,rfl,(List.append_nil _).symm⟩

def undo : Removal (c.insertEdge d) d where
  R := c.right
  L := c.left
  edges := H.edges
  inner := H.inner
  vertices := c.others
  face := d.twin :: c.left.darts
  u := d.twin :: c.right.start :: c.U.tail
  v := d :: c.left.start :: c.V.tail
  ur := c.U.tail
  vr := c.V.tail
  es := .refl _
  fs := .refl _
  vs := .refl _
  outerCut := after _ _
  innerCut := after _ _
  atU := after _ _
  atV := after _ _

theorem outer : H.outer = c.right.darts ++ c.left.darts := by
  rw [← c.rightU,← c.leftU]
  exact c.U.cut

theorem undo_partition : (c.undo d).graph.Partitions := by
  refine ⟨c.U.partition.unique,?_,?_⟩
  · have h := c.vertices
    rw [Series.Branch.darts,Series.Branch.darts,c.startU,c.startV,List.append_assoc] at h
    exact h
  · change ((c.right.darts ++ c.left.darts) :: H.inner).flatten.Perm (darts H.edges)
    rw [← c.outer]
    exact c.U.partition.walks

private theorem rows {A : Type} {x y u v : List A} {l z : List (List A)}
    (p : l.Perm (x :: y :: z)) (a : x.IsRotated u) (b : y.IsRotated v) :
    SameRows l (u :: v :: z) := by
  refine ⟨by rw [p.length_eq]; simp,?_,?_⟩
  · intro w hw
    have h := p.mem_iff.mp hw
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact ⟨_,List.mem_cons_self,a⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,b⟩
    · exact ⟨_,by simp [h],.refl w⟩
  · intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl|rfl|h
    · exact ⟨_,p.mem_iff.mpr List.mem_cons_self,a⟩
    · exact ⟨_,p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),b⟩
    · exact ⟨_,p.mem_iff.mpr (by simp [h]),.refl w⟩

theorem same : SameCut H (c.undo d).graph := by
  refine ⟨c.U.partition,c.undo_partition d,.refl _,?_,?_,c.outer⟩
  · apply rows (c.U.split.trans (.cons _ c.split))
    · change (c.U.before ++ c.U.after).IsRotated (c.right.start :: c.U.tail)
      rw [← c.startU,← c.U.block]
      exact List.isRotated_append
    · change (c.V.before ++ c.V.after).IsRotated (c.left.start :: c.V.tail)
      rw [← c.startV,← c.V.block]
      exact List.isRotated_append
  · exact ⟨rfl,fun x h => ⟨x,h,.refl _⟩,fun x h => ⟨x,h,.refl _⟩⟩

end ConvexOrthogonal.Parallel.Branch
