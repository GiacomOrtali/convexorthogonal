import ConvexOrthogonal.SeriesParallel.CompactDrawing

/-!
§4.5 th:28. A rotation list carrying the preceding angles, and
a directed edge selecting the outside, determine the shape of the
drawing on the given incidences. Neither optimum nor port choices
are used in this uniqueness proof.
-/
namespace ConvexOrthogonal.Recover.Compact.Tape
open Plane PortRecord
variable {E : Type} {H G K : Plane E} {s z : Shape E}
    {d : Dart E} {l : Tape E}

private theorem tick_injective {a b : Option Letter} (h : ticks a = ticks b) : a = b := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
    first | rfl | exact absurd h (by decide)

theorem Represents.unique (g : Represents l d G s) (k : Represents l d K z)
    (hi : H.Input) (hg : Embeds H G) :
    G.vertices = K.vertices ∧ G.edges = K.edges ∧ s = z := by
  have he : G.edges = K.edges := by
    have e := congrArg (List.map Prod.fst) (g.words.symm.trans k.words)
    simpa [chunks,Function.comp_def] using e
  have hv := g.vertices.symm.trans k.vertices
  refine ⟨hv,he,?_⟩
  have all (e) : e ∈ G.edges := hg.edges.mem_iff.mpr (hi.allEdges e)
  have bend : s.bends = z.bends := by
    funext x
    have e := g.words.symm.trans k.words
    rw [← he,chunks,chunks] at e
    exact congrArg Prod.snd (List.map_inj_left.mp e x (all _))
  have angle : s.sector = z.sector := by
    funext x
    have mem : x ∈ G.vertices.flatten :=
      hg.part.vertices.mem_iff.mpr ((mem_darts _ _).mpr (all _))
    obtain ⟨row,r,hx⟩ := List.mem_flatten.mp mem
    rw [← g.vertices] at r
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp r
    exact tick_injective (List.map_inj_left.mp ((g.angles v m).symm.trans (k.angles v m)) _ hx)
  cases s
  cases z
  exact (Shape.mk.injEq ..).mpr ⟨angle,bend⟩

end ConvexOrthogonal.Recover.Compact.Tape
