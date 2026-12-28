import ConvexOrthogonal.External.FanSymbolic
import ConvexOrthogonal.GeneralBiconnected.StoredRotations

/-! §5.6 th:general-variable-embedding. The static rotations give
the diagrams needed by the executable reference solver. For every
such representation of the static data, the result has optimal
geometric cost. No complexity bound for enumeration is asserted. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Mixed SPQR.Direction Plane Plane.Removal Table Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2600000
set_option Elab.async false
theorem reference_original_cycles {N E V X : Type} {D : Data N E V} (C : Cycles D) {H : Plane E}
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
        let Geometry := ∀ i, (I.program i).Geometry (R.regions v every) (R.regions v every i)
        Nonempty Geometry ∧
        ∀ (geo : Geometry) (ext : ∀ u ∈ ts, MixedOrders H R v every u),
          (z.optimalRef c.input ext s order ok uniq seen geo).value = minimum (DrawCost H M)) := by
  intro P W v every ds' ids
  obtain ⟨s,R,ts,up,down,p,ok,inc,origin,dart,hu,hd,size,go⟩ :=
    symbolic_original_cycles C c norm all full ne bundles deg rigid simple nn nd ht hc root j t
  refine ⟨s,R,ts,up,down,p,ok,inc,origin,dart,hu,hd,size,?_⟩
  intro orders
  obtain ⟨a,z,h⟩ := go orders
  refine ⟨a,z,z.diagrams c.input,?_⟩
  intro geo ext
  exact (z.value c.input ext s _ ok (p.symm.nodup (C.directions_nd nn nd))
    (fun i => p.mem_iff.mpr (C.directions_full all full i)) geo).trans (h ext).1

end ConvexOrthogonal.External
