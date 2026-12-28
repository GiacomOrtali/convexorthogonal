import ConvexOrthogonal.GeneralBiconnected.RMarkings
import ConvexOrthogonal.GeneralBiconnected.LensMirror
import ConvexOrthogonal.SeriesParallel.RemovalRotation

/-!
# §5.4. The two support cuts from reference-edge deletion

With the reference dart on the outside, the right path lies on the
old outer walk. The left path lies on the former inside walk. Mirroring
the cut graph exchanges those roles and reverses the traversal of
each path. No assumption on face sizes or on separation of the two
reference darts is needed in addition to the partition and removal.
-/
namespace ConvexOrthogonal.SPQR.RStep.CutFaces
open Oracle Plane
variable {N E V J : Type} {D : Data N E V} {G : Plane (Direction D.tree)}
    {x : Dart (Direction D.tree)} (r : G.Removal x) (R : RStep D x.1 J)
    (part : G.Partitions)

include part in
private theorem split_ref :
    x.twin ∉ G.outer ∧ x ∉ r.face := by
  have dis := part.walks.symm.nodup (darts_nodup _ part.unique)
  rw [List.flatten_cons,List.nodup_append] at dis
  have hf := r.fs.mem_iff.mpr List.mem_cons_self
  exact ⟨fun h => dis.2.2 _ h _ (List.mem_flatten.mpr ⟨_,hf,r.innerCut.mem⟩) rfl,
    fun h => dis.2.2 _ r.outerCut.mem _ (List.mem_flatten.mpr ⟨_,hf,h⟩) rfl⟩

include part in
private theorem left_edge {y} (h : y ∈ r.L.darts) : y.1 ∈ r.edges :=
  (mem_darts y r.edges).mp ((r.partitions part).walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,List.mem_cons_self,List.mem_append_right _ h⟩))

include part in
private theorem right_edge {y} (h : y ∈ r.R.darts) : y.1 ∈ r.edges :=
  (mem_darts y r.edges).mp ((r.partitions part).walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,List.mem_cons_self,List.mem_append_left _ h⟩))

variable (name : Dart (Direction D.tree) → J × Bank)
    (label : ∀ y : Dart (Direction D.tree), y.1 ∈ r.edges → (R.wire (name y).1).1.flip = y.1)

/-- The map from physical darts to bank occurrences need only be
correct on the surviving edges. -/
def fromRemoval
    (l : R.order.paths.l :: R.order.paths.ls = r.L.darts.map name)
    (t : R.order.paths.r :: R.order.paths.rs = r.R.darts.map name) : R.CutFaces G where
  side := !x.2
  left := r.face
  right := G.outer
  hf := List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self)
  hg := List.mem_cons_self
  atLeft := r.innerCut.mem
  atRight := by simpa using r.outerCut.mem
  separate := (split_ref r part).1
  pathL z hz := by
    rw [l] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rw [label y (left_edge r part hy)]
    exact List.mem_map_of_mem (r.innerCut.perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  pathR z hz := by
    rw [t] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rw [label y (right_edge r part hy)]
    exact List.mem_map_of_mem (r.outerCut.perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))

/-- The two paths when the reflected embedding is read with the
same order of the poles. -/
def fromMirror
    (l : R.order.paths.l :: R.order.paths.ls = (Lens.Mirror.walk r.R.darts).map name)
    (t : R.order.paths.r :: R.order.paths.rs = (Lens.Mirror.walk r.L.darts).map name) :
    R.CutFaces G where
  side := x.2
  left := G.outer
  right := r.face
  hf := List.mem_cons_self
  hg := List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self)
  atLeft := r.outerCut.mem
  atRight := r.innerCut.mem
  separate := (split_ref r part).2
  pathL z hz := by
    rw [l] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    rw [label e.twin (right_edge r part (y:=e) he)]
    exact List.mem_map.mpr ⟨e,r.outerCut.perm.mem_iff.mpr (List.mem_cons_of_mem _ he),rfl⟩
  pathR z hz := by
    rw [t] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    rw [label e.twin (left_edge r part (y:=e) he)]
    exact List.mem_map.mpr ⟨e,r.innerCut.perm.mem_iff.mpr (List.mem_cons_of_mem _ he),rfl⟩

end ConvexOrthogonal.SPQR.RStep.CutFaces
