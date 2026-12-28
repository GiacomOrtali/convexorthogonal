import ConvexOrthogonal.GeneralBiconnected.ContextAngles
import ConvexOrthogonal.GeneralBiconnected.ContextWords

/-! §4 le:21(b). The enclosing partial representation is built
with the same state and the exact claimed cost after replacement. -/
namespace ConvexOrthogonal.Oracle.Seam.Replacement
open PartialShape
variable {J E : Type} {S : Seam J E} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}
    {T : Skeleton S} {p : PartialShape T.graph}
    (h : Replacement S k x s) [DecidableEq J] [DecidableEq E] (g : Reads T p q)
include g

theorem partial_result :
    ∃ z : PartialShape (h.fill T).graph, Reads (h.fill T) z q ∧
      (h.fill T).graph.cost z.shape =
        T.graph.cost p.shape + Item.cost x - Item.cost (S.item k) := by
  have one := h.path_word T.paths.l T.paths.ls q.kind.left
  have two := h.path_word T.paths.r T.paths.rs q.kind.right
  have faces := h.internal T (by
    intro l hl
    rw [← g.shape]
    exact (p.internal l hl).2)
  have ul := g.state.2.2.2.1
  have vr := g.state.2.2.2.2
  rw [g.right] at ul
  rw [g.left] at vr
  obtain ⟨uo,ui⟩ := h.record g T.paths.r ul
  obtain ⟨vo,vi⟩ := h.record g T.paths.l vr
  let z : PartialShape (h.fill T).graph := {
    shape := h.put.shape
    angle := h.put.angle T.paths q
    left := h.put.left T.paths
    right := h.put.right T.paths
    kind := q.kind
    partition := (h.fill T).partitions
    euler := (h.fill T).euler_graph
    sectors := h.totals g
    sizes := fun d _ => h.put.sizes T.paths q d
    internal := fun l m => ⟨fun _ a =>
      h.put.measured T.paths q (h.fill T).partitions (h.fill T).cut
        (List.mem_append_right _ (List.mem_flatten.mpr ⟨l,m,a⟩)),faces l m⟩
    cut := (h.fill T).cut
    left_measured := fun _ a => h.put.measured T.paths q (h.fill T).partitions (h.fill T).cut
      (List.mem_append_left _ (List.mem_append_right _ a))
    right_measured := fun _ a => h.put.measured T.paths q (h.fill T).partitions (h.fill T).cut
      (List.mem_append_left _ (List.mem_append_left _ a))
    left_ok := one.2.mp (by
      have := p.left_ok
      rw [g.state.1,g.left,g.shape] at this
      exact this)
    right_ok := two.2.mp (by
      have := p.right_ok
      rw [g.state.1,g.right,g.shape] at this
      exact this) }
  refine ⟨z,⟨rfl,rfl,rfl,rfl,?_,?_,⟨_,uo,rfl,ui,?_⟩,⟨_,vo,rfl,vi,?_⟩⟩,?_⟩
  · have l := g.state.2.1
    rw [L,g.left,g.shape] at l
    exact one.1.symm.trans l
  · have r := g.state.2.2.1
    rw [PartialShape.R,g.right,g.shape] at r
    exact two.1.symm.trans r
  · change q.portU.alpha = (h.put.angle T.paths q (h.put.right T.paths).start).toNat
    rw [h.put.angle_u,Int.toNat_natCast]
  · change q.portV.alpha = (h.put.angle T.paths q (h.put.left T.paths).start).toNat
    rw [h.put.angle_v T.paths q (h.fill T).partitions (h.fill T).cut,Int.toNat_natCast]
  · change (h.fill T).graph.cost h.put.shape = _
    rw [g.shape]
    have := h.lengthCost T
    omega

end ConvexOrthogonal.Oracle.Seam.Replacement
