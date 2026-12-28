import ConvexOrthogonal.GeneralBiconnected.RBlocks

/-! §2 le:spqr. At either reference pole exactly the outside block
is removed. All other real vertex rows survive in their entirety.
These equalities are up to permutation, as required before selecting
the rotation or reading any child state. -/
namespace ConvexOrthogonal.SPQR
open Plane
variable {N E V J : Type} {D : Data N E V} {H : Plane E} {L : Ports D}
    {d : Direction D.tree} {G : Plane (Direction D.tree)} {i : N}
    {u v : PoleSpec (Dart E)}

namespace RBlocks
variable (B : RBlocks D G i) {l xs : List (TokenAt D)} {x : TokenAt D}

theorem pole (p : G.CutSurface) (hl : l ∈ G.vertices) (cut : After l x xs)
    (parent : Lens.AtPort D i x.1.dst (B.base x) u) :
    (xs.flatMap B.block).Perm u.inside := by
  obtain ⟨_,s⟩ := B.rows l hl
  have pm := B.port x ((s x).mp cut.mem).1
  have eq : (B.spec x).outside.Perm u.inside := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mp (B.spec x).distinct).2.1
      (List.nodup_append.mp u.distinct).1).mpr
    intro a
    rw [pm.outside,parent.inside]
  have front := cut.perm.symm.flatMap_right B.block
  rw [List.flatMap_cons] at front
  exact ((List.perm_append_left_iff _).mp ((front.trans (B.total p hl cut.mem)) :
      ((B.spec x).inside ++ xs.flatMap B.block).Perm
        ((B.spec x).inside ++ (B.spec x).outside))).trans eq

theorem internal (p : G.CutSurface) (hl : l ∈ G.vertices)
    (named : ∀ a : TokenAt D, a.1 ∈ G.edges → (B.spec a).OnGraph H) :
    ∃ ys ∈ H.vertices, (l.flatMap B.block).Perm ys := by
  have len := p.degree l hl
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (by intro eq; simp [eq] at len)
  obtain ⟨w,hw,h⟩ := named x ((mem_darts x _).mp
    (p.part.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hx⟩)))
  exact ⟨w,hw,(B.total p hl hx).trans h⟩

end RBlocks

namespace Mirrors
variable (m : Mirrors D d J)

theorem swap_rows (xs ys : List (J × Oracle.Bank)) (L : Ports D) (p : xs.Perm ys) :
    (m.back.darts L xs).Perm (m.front.darts L ys) := by
  unfold RStep.darts RStep.spec
  rw [m.labels]
  exact p.flatMap_right _

theorem wired (h : m.front.Wired H L u v) : m.family.Wired H L u v := by
  intro t ht
  change t ∈ [m.front,m.back] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact h
  refine ⟨h.separate,?_,?_,?_⟩
  · exact (m.swap_rows _ _ L (by rw [m.first]; exact List.reverse_perm _)).trans h.first
  · exact (m.swap_rows _ _ L (by rw [m.second]; exact List.reverse_perm _)).trans h.second
  · intro l hl
    obtain ⟨k,hk,p⟩ := m.other l hl
    obtain ⟨w,hw,eq⟩ := h.inside k hk
    exact ⟨w,hw,(m.swap_rows _ _ L (p.perm.trans (List.reverse_perm _))).trans eq⟩

end Mirrors
end ConvexOrthogonal.SPQR
