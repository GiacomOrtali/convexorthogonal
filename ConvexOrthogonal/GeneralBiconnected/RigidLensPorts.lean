import ConvexOrthogonal.GeneralBiconnected.RigidPoles
import ConvexOrthogonal.GeneralBiconnected.RigidUnpriced

/-! §5.2. At an edge of a triconnected skeleton, the rest of each
endpoint row has at least two blocks, each with a genuine dart.
Consequently both poles admit the lens interface. An initial record
is needed only to initialize the gadget before assigning the actual
exterior order and sectors. -/
namespace ConvexOrthogonal

namespace PoleSpec
variable {X : Type}

/-- An initial full record for any pole of a graph of degree at most four. -/
def initialPort (p : PoleSpec X) (bound : (p.inside ++ p.outside).length ≤ 4) :
    PortRecord p where
  block := p.inside
  rest := p.outside
  sectors := if (p.inside ++ p.outside).length = 2 then [2,2]
    else if (p.inside ++ p.outside).length = 3 then [2,1,1] else [1,1,1,1]
  block_perm := .refl _
  rest_perm := .refl _
  sizes := by
    have low : 2 ≤ (p.inside ++ p.outside).length := by
      have := List.length_pos_of_ne_nil p.inside_ne
      have := List.length_pos_of_ne_nil p.outside_ne
      rw [List.length_append]
      omega
    split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega
  positive := by split_ifs <;> decide
  total := by split_ifs <;> decide

end PoleSpec

namespace SPQR
open Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
  {G : Plane (Direction D.tree)} {i : N} {x : TokenAt D}
  {r : G.Removal x} {d : Direction D.tree}

namespace RBlocks

private theorem pieces (B : RBlocks D G i) (ls : List (TokenAt D)) :
    ls.length ≤ (ls.flatMap B.block).length := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons a ls ih =>
    have yes : 0 < (B.block a).length := List.length_pos_of_ne_nil (B.spec a).inside_ne
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem exterior (B : RBlocks D G i) (p : G.CutSurface)
    (degree : ∀ l ∈ G.vertices, 3 ≤ l.length)
    (a : TokenAt D) (mem : a.1 ∈ G.edges) : 2 ≤ (B.spec a).outside.length := by
  obtain ⟨l,m,h⟩ := List.mem_flatten.mp (p.part.vertices.mem_iff.mpr ((mem_darts a _).mpr mem))
  have size := (B.total p m h).length_eq
  have large := degree _ m
  obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp h
  rw [List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append,
    List.length_append,block] at size
  rw [List.length_append,List.length_cons] at large
  have := B.pieces left
  have := B.pieces right
  omega

end RBlocks

namespace Cuts

theorem outside_at (c : Cuts D H) (z : RStar D r) (g : Labelled D G)
    (toR : d.dst = x.1.src) (b : Bool) : 2 ≤ (c.spec d b).outside.length :=
  (c.blocks z g).exterior z.surface z.degree (d.flip,b) ((z.labels d.flip).mpr toR)

theorem port_bound (c : Cuts D H) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
    (d : Direction D.tree) (b : Bool) :
    ((c.spec d b).inside ++ (c.spec d b).outside).length ≤ 4 := by
  obtain ⟨l,m,p⟩ := c.named d b
  rw [p.length_eq]
  exact degree _ m

end Cuts
end SPQR
end ConvexOrthogonal
