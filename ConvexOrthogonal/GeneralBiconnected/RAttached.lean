import ConvexOrthogonal.GeneralBiconnected.RPoleRows

/-! §§2, 5.3. From named SPQR incidences to the wiring of the
two rigid orders. The bit for each child specifies the port to
substitute for the false dart in the skeleton. -/
namespace ConvexOrthogonal.SPQR
open Plane
variable {N E V J : Type} {D : Data N E V} {H : Plane E} {L : Ports D}
    {G : Plane (Direction D.tree)} {x : Dart (Direction D.tree)} {r : G.Removal x}
    {u v : PoleSpec (Dart E)}

def atEnd (L : Ports D) (bits : Direction D.tree → Bool) (a : TokenAt D) :=
  if a.2 then (L (a.1.flip,bits a.1)).2 else (L (a.1.flip,bits a.1)).1

namespace RStar
variable (z : RStar D r) (n : RNames r.edges J) (bits : Direction D.tree → Bool)
    (B : RBlocks D G x.1.src)
    (ports : ∀ a : TokenAt D, a.1 ∈ G.edges → B.spec a = atEnd L bits a)

include ports in
theorem blocks (l : List (TokenAt D)) (hl : l ∈ r.graph.vertices) :
    (z.mirrors n (bits ∘ n.edge)).front.darts L (l.map n.code) = l.flatMap B.block := by
  unfold RStep.darts
  rw [List.flatMap_map,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  have edge := (mem_darts a _).mp (z.cut.part.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨l,hl,ha⟩))
  have mem := r.es.mem_iff.mpr (List.mem_cons_of_mem _ edge)
  have spec : (z.mirrors n (bits ∘ n.edge)).front.spec L (n.code a) = B.spec a := by
    rw [ports a mem]
    obtain ⟨e,b⟩ := a
    cases b
    · change (L ((n.edge (n.key e)).flip,bits (n.edge (n.key e)))).1 =
        (L (e.flip,bits e)).1
      rw [n.left e edge]
    · change (L ((n.edge (n.key e)).flip,bits (n.edge (n.key e)))).2 =
        (L (e.flip,bits e)).2
      rw [n.left e edge]
  exact congrArg PoleSpec.inside spec

variable (named : ∀ i, Named H (L i).1 (L i).2)
    (first : Lens.AtPort D x.1.src x.1.dst (B.base x.twin) u)
    (second : Lens.AtPort D x.1.src x.1.dst (B.base x) v)
    (diff : B.base x.twin ≠ B.base x)

include ports first second named diff in
theorem wired : (z.mirrors n (bits ∘ n.edge)).family.Wired H L u v := by
  apply Mirrors.wired
  constructor
  · intro a ha hb
    exact diff ((((first.inside a).mp ha).2).symm.trans (((second.inside a).mp hb).2))
  · change (z.mirrors n (bits ∘ n.edge)).front.darts L
      ((r.R.start :: r.ur).map n.code) |>.Perm u.inside
    rw [z.blocks n bits B ports _ List.mem_cons_self]
    exact B.pole z.surface (r.vs.mem_iff.mpr List.mem_cons_self) r.atU first
  · change (z.mirrors n (bits ∘ n.edge)).front.darts L
      ((r.L.start :: r.vr).map n.code) |>.Perm v.inside
    rw [z.blocks n bits B ports _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact B.pole z.surface (r.vs.mem_iff.mpr (by simp)) r.atV second
  · intro xs hx
    change xs ∈ r.vertices.map (List.map n.code) at hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    rw [z.blocks n bits B ports l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))]
    apply B.internal z.surface (r.vs.mem_iff.mpr (by simp [hl]))
    intro a ha
    rw [ports _ ha,atEnd]
    split
    · exact (named _).2
    exact (named _).1

end RStar
end ConvexOrthogonal.SPQR
