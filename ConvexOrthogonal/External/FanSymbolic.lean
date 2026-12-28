import ConvexOrthogonal.SeriesParallel.NodeFanWork
import ConvexOrthogonal.GeneralBiconnected.ROpenGenerate
import ConvexOrthogonal.GeneralBiconnected.MixedOptimize
import ConvexOrthogonal.GeneralBiconnected.CutFlags
import ConvexOrthogonal.GeneralBiconnected.FanRigid
import ConvexOrthogonal.External.RotationCost

/-! §5.6 th:general-variable-embedding. Correctness and optimality
starting with the original decomposition. No catalog, slot
installation or flow solution is a parameter. The external SPQR
ordering results are used for child lenses and for real roots.
The time cost of finding an optimal flow is a separate question. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Mixed SPQR.Direction Plane Plane.Removal Table Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2600000
set_option Elab.async false
theorem symbolic_original_cycles {N E V X : Type} {D : Data N E V} (C : Cycles D) {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    [DecidableEq E] [DecidableEq V]
    {ns : List N} {ds : List (Direction D.tree)} {B : Skeletons D ds}
    (c : Cuts D H) (norm : Normalized D ds) (all : ∀ i, i ∈ ns) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (bundles : ∀ i, D.kind i = .P → Cuts.BundleAt D i)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (simple : ∀ U : Type, ∀ [Fintype U], BiconnectedBoundaries U (Direction C.refineData.tree))
    (nn : ns.Nodup) (nd : ds.Nodup)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
    (root : N) (j : Addresses N) (t : Addresses E) :
    let P := C.cuts c
    let W := C.skeletons all full B
    let v := C.nodes ns
    let every := C.nodes_full all
    let ds' := C.directions ns ds
    let ids := C.addresses j ns nn all
    ∃ (s : Slots C.refineData.tree) (R : Rotations W.Children C.refineData P.ports)
      (ts : List (Trial C.refineData)) (up down : List (Direction C.refineData.tree))
      (p : (up ++ down).Perm ds') (ok : (up ++ down).Pairwise Ready)
      (inc : ∀ i, (R i).Incidences H (W.graph i.1.src)),
      let order := up ++ down
      let seen := fun i => p.mem_iff.mpr (C.directions_full all full i)
      let uniq := p.symm.nodup (C.directions_nd nn nd)
      let flags := P.flags s ids t ok seen
      let marks := Nearest.lookup ids t (Nearest.fill ids t C.refineData order H.edges)
      (∀ i, LocalOrder.Origin (L:=P.ports) W i (R i)) ∧
      ts.map Trial.dart = darts H.edges ∧
      (∀ i ∈ up, ¬i.contains (C.fan.first root)) ∧
      (∀ i ∈ down, i.contains (C.fan.first root)) ∧
      s.size + 6 ≤ 8 * H.vertices.length ∧
      (Rotations.Pertinent inc v every marks →
        ∃ (a : R.Kits) (z : R.Setup v every (R.useCache a s flags) H ts),
        let I := R.machine (R.useCache a s flags)
        ∀ ext : ∀ u ∈ ts, MixedOrders H R v every u,
          I.solve s order ts = minimum (DrawCost H M) ∧
          (I.program.optimize v every s order ok uniq seen ts c.input
            (z.layout c.input) (MixedOrders.orders ext)).value = I.solve s order ts) := by
  intro P W v every ds' ids
  have refn := C.decomposition norm all full ne bundles
  have sizes := C.linear norm all full ne c nn nd deg
  have ri := C.rigid all full B ne rigid
  obtain ⟨R,ts,inc,origin,dart,ends⟩ := P.generated refn deg ri simple
  obtain ⟨s,size⟩ := Slots.exists_numbering ds' (C.directions_full all full)
  obtain ⟨up,down,p,x,y,ok⟩ := Direction.two_passes (C.fan.first root) v every ds'
  refine ⟨s,R,ts,up,down,p,ok,inc,origin,dart,x,y,?_,?_⟩
  · rw [size]
    exact sizes.2.1
  intro orders
  have seen := fun i => p.mem_iff.mpr (C.directions_full all full i)
  have uniq := p.symm.nodup (C.directions_nd nn nd)
  obtain ⟨a,mat⟩ := Rotations.generate ri deg (Nearest.correct ids t c.input ok seen) orders origin
  let z := (P.supplied_cached s ids t ok seen inc dart ends a mat).setup c.input
  refine ⟨a,z,?_⟩
  intro I ext
  exact ⟨rotation_cost c.input z ext ht hc s ok uniq seen,
    (I.program.optimum v every s _ ok uniq seen ts c.input (z.layout c.input)
      (MixedOrders.orders ext)).trans (z.cost c.input ext s ok uniq seen).symm⟩

end ConvexOrthogonal.External
