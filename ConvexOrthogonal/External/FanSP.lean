import ConvexOrthogonal.GeneralBiconnected.FanRefinement
import ConvexOrthogonal.External.CompactSP
import ConvexOrthogonal.SeriesParallel.NodeFanWork
import ConvexOrthogonal.SeriesParallel.CompactFaces

/-! §4 th:28. Start from the cyclic order of each original series
skeleton. Include enumeration and indexing of the refinement and
emission of the explicit combinatorial drawing in the scan counts.
The input labels already name the endpoints, ranks, nodes, poles
and darts. Generation of local instructions is still existential. -/
namespace ConvexOrthogonal
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} (C : Cycles D)
    [DecidableEq N] {ns : List N} {ds : List (Direction D.tree)}
    (all : ∀ i, i ∈ ns) (full : ∀ i, i ∈ ds) (ne : Nonempty (Direction D.tree))

include all full ne in
theorem SPQR.Cycles.directions_ne : C.directions ns ds ≠ [] := by
  obtain ⟨d⟩ := ne
  exact List.ne_nil_of_mem (C.directions_full all full (C.lift d))

namespace External
variable {H : Plane E}
    [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    [DecidableEq E] [DecidableEq V]
    (c : Cuts D H) (norm : Normalized D ds) (bundles : ∀ i, D.kind i = .P → Cuts.BundleAt D i)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (nn : ns.Nodup) (nd : ds.Nodup)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include norm bundles deg nr nn nd ht hc
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem sp_original_cycles (j : Addresses N) (t : Addresses V)
    (hj : j.size = ns.length) (hts : t.size = H.vertices.length) :
    let b := C.nodeIndex j ns nn all (C.directions ns ds) (C.directions_full all full)
      (C.directions_ne all full ne)
    let n := H.vertices.length
    let P := C.cuts c
    let named := C.nodes_full all
    ∃ (I : Instructions C.refineData P.ports) (r : Trial C.refineData)
        (rs : List (Trial C.refineData)) (lay : I.Layout H (r :: rs)),
      let ts := r :: rs
      let plan := I.traversal
      let s := b.slots plan I.bounded
      let order := plan.order ((C.nodes ns).length+1) r.wire.1
      let part := Cuts.charges C.refineData H t plan s order
      ts.map Trial.dart = darts H.edges ∧
      (C.nodes ns).length + 2 ≤ 2*H.edges.length ∧
      (C.directions ns ds).length + 6 ≤ 8*n ∧
      C.prepareWork j ns ds + part ≤ 3497*n ∧
      (∀ i, WireCache.read s (Cuts.table t plan s P named (plan.sweeps _ _).1
        (plan.sweeps _ _).2.1 (plan.full named r.leaf)) i = some (P.ports i)) ∧
      ∀ ext : I.Orders (C.nodes ns) named H ts,
        let out := I.compact (C.nodes ns) named b ts c.input lay ext
        out.value = minimum (DrawCost H M) ∧
        (out.drawing = none ↔ ¬∃ G, Embeds H G ∧ ∃ z, G.Convex z) ∧
        (∀ x, out.drawing = some x → x.Optimal H ∧ x.size ≤ 2+26*n ∧
          (∀ a ∈ x.data.words, a.2.length ≤ 7) ∧ x.data.words.length = H.edges.length) ∧
        C.prepareWork j ns ds + part +
          (I.dfsWork b false ts + I.second b ts out.value + out.debit + out.emission) ≤
          (3497 + Instructions.drawFactor)*n := by
  intro b n P named
  have refn := C.decomposition norm all full ne bundles
  have sizes := C.linear norm all full ne c nn nd deg
  have init := (C.prepare_linear hj sizes.1 sizes.2.1 (c.input.part.max_edges deg)).2
  obtain ⟨I,r,rs,lay,darts,pk,fee,exactCost⟩ :=
    sp_compact P refn deg (fun x => nr x.1) named (C.nodes_nd nn)
      (C.directions_nd nn nd) ht hc b t hts
  have base : C.prepareWork j ns ds + Cuts.charges C.refineData H t I.traversal
      (b.slots I.traversal I.bounded)
      (I.traversal.order ((C.nodes ns).length+1) r.wire.1) ≤ 3497*n :=
    (Nat.add_le_add init fee).trans (by rw [← Nat.add_mul])
  refine ⟨I,r,rs,lay,darts,sizes.1,sizes.2.1,base,pk,?_⟩
  intro ext out
  obtain ⟨empty,sol,steps⟩ := Instructions.compact_drawing named b c.input lay ext (C.nodes_nd nn) deg
  refine ⟨(exactCost ext).1,empty,sol,?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add base steps

end External
end ConvexOrthogonal
