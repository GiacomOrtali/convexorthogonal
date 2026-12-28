import ConvexOrthogonal.GeneralBiconnected.ROpening
import ConvexOrthogonal.GeneralBiconnected.RNames

/-! §2 le:spqr. Produce the entire ROrder.Planar certificate from the
cut plane surface, for any bijective naming of the remaining edges. -/
namespace ConvexOrthogonal.Plane.Opening
open SPQR Oracle
variable {E J : Type} {W : Plane E} (s : Opening W) (h : W.CutSurface)
    (n : RNames W.edges J)

def order (s : Opening W) (h : W.CutSurface) (n : RNames W.edges J) : ROrder J where
  keys := W.edges.map n.key
  paths := ⟨n.code s.L.start,s.L.rest.map n.code,n.code s.R.start,s.R.rest.map n.code⟩
  U := s.U.map n.code
  V := s.V.map n.code
  vertices := s.rest.map (List.map n.code)
  inner := W.inner.map (List.map n.code)
  nodup := by
    apply List.Nodup.map_on _ h.part.unique
    intro i hi j hj eq
    exact (n.left i hi).symm.trans ((congrArg n.edge eq).trans (n.left j hj))
  all j := List.mem_map.mpr ⟨_,n.home j,n.right j⟩

theorem rotations : (s.order h n).rotations = W.vertices.map (List.map n.code) := by
  rw [s.rows]
  rfl

theorem faces : (s.order h n).faces = (W.outer :: W.inner).map (List.map n.code) := by
  rw [List.map_cons,s.cut,List.map_append]
  rfl

theorem planar : (s.order h n).Planar := by
  constructor
  · rw [s.rotations]
    exact n.partition h.part.vertices
  · rw [s.faces]
    exact n.partition h.part.walks
  · rw [s.rotations]
    simpa [order] using h.euler
  · rw [s.rotations,s.faces]
    exact n.ordered h
  · rw [s.rotations,s.faces]
    exact n.simple h
  · apply n.reaches h.connected
    intro l hl x hx y hy
    unfold ROrder.contact
    rw [s.rotations]
    exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,(n.code x).2,(n.code y).2,
      List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    simpa using h.lengths v hv

end ConvexOrthogonal.Plane.Opening
