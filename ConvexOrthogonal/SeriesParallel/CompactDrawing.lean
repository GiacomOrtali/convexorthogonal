import ConvexOrthogonal.PlaneGraphs.Size
import ConvexOrthogonal.SeriesParallel.CompactTriple
import ConvexOrthogonal.SeriesParallel.CompactFinish
import ConvexOrthogonal.SeriesParallel.CompactCount

/-!
§4.5 th:28. A concrete output with bend words in storage orientation,
the cyclic rotation and preceding angle at every dart, and the dart
marking the outer face. These are lists supplied directly by the
algorithm. No child plane is materialized by the emitter.
-/
namespace ConvexOrthogonal.Recover.Compact
open Plane Plane.Removal PortRecord
variable {E : Type} {H : Plane E} {n : Nat}

structure Drawing (E : Type) where
  root : Dart E
  data : Tape E

namespace Certificate
variable (c : Certificate H n)

def draw : Drawing E :=
  ⟨c.d,(c.tree.emit Tape.empty).finalize c.d c.s c.a c.w⟩

theorem draw_eq : c.draw = ⟨c.d,c.tree.records.finalize c.d c.s c.a c.w⟩ := by
  rw [draw,Choice.emit_eq,Tape.append_empty]

theorem realizes [DecidableEq E] :
    ∃ S : Solution H n, c.draw.data.Represents c.draw.root S.graph S.shape := by
  obtain ⟨x,hx⟩ := c.tree.fits
  let b := hx.child x.state
  let r := b.branch.undo c.d
  let e := b.branch.same c.d
  let p := e.copy x.p
  have emb := Rooted.embeds (s:=c.s) c.input c.root x.member b
  have ok : r.Accepted c.a c.w p :=
    winning_test c.valid (e.state x.state) rfl rfl c.passes c.accepted
  obtain ⟨cv,hc⟩ := r.insert_valid emb.part ok
  have cost : r.graph.cost p.shape = c.m := (e.cost x.p.shape).symm.trans x.cost
  rw [draw_eq]
  exact ⟨⟨_,r.insert c.a c.w p,emb,cv,hc.trans (by rw [cost,c.cost])⟩,
    Tape.completed hx x.state b rfl emb.part ok.1⟩

end Certificate

namespace Tape
variable {G : Plane E} {d : Dart E} {l : Tape E} {z : Shape E}

theorem Represents.words_count (h : Represents l d G z) : l.words.length = G.edges.length := by
  simp [h.words,chunks]

theorem Represents.rotation_count (h : Represents l d G z) : l.rows.length = G.vertices.length := by
  simpa using congrArg List.length h.vertices

theorem Represents.bends (h : Represents l d G z) :
    (l.words.map (fun x => x.2.length)).sum = G.cost z := by
  simp [h.words,chunks,Plane.cost,Function.comp_def]

theorem Represents.ticks_count (h : Represents l d G z) (p : G.Partitions) :
    (l.rows.map (fun r => r.2.length)).sum = 2*G.edges.length := by
  have a : l.rows.map (fun r => r.2.length) = (l.rows.map Prod.fst).map List.length := by
    rw [List.map_map]
    exact List.map_congr_left (fun r hr => by simp [h.angles r hr])
  rw [a,h.vertices,← List.length_flatten,p.vertices.length_eq,darts_length]

theorem Represents.darts_count (h : Represents l d G z) (p : G.Partitions) :
    (l.rows.map Prod.fst).flatten.length = 2*G.edges.length := by
  rw [h.vertices,p.vertices.length_eq,darts_length]

end Tape
end ConvexOrthogonal.Recover.Compact
