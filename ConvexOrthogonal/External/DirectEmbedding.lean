import ConvexOrthogonal.External.FanReference
import ConvexOrthogonal.GeneralBiconnected.DirectLocation
import ConvexOrthogonal.GeneralBiconnected.DirectGenerate
import ConvexOrthogonal.GeneralBiconnected.DirectPass
import ConvexOrthogonal.GeneralBiconnected.MixedCacheSpace

/-! §5.4 th:general-variable-embedding. One uniform constant for all
inputs. The time account combines measured table and closure work,
independent component calls with rounding, a linear scan allowance per
attempt and a final linear allowance. No bound on storage is used. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Mixed SPQR.Direction Plane Plane.Removal Table Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option Elab.async false

theorem th_general_variable_embedding {S : Solver} {K : Rounder}
    (hs : VanDenBrand S) (hk : KangPayor K) (extra : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ cst : ℝ, 0 ≤ cst ∧ ∀ {N E V X : Type} {D : Data N E V} (C : Cycles D) {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    [DecidableEq E] [DecidableEq V]
    {ns : List N} {ds : List (Direction D.tree)} {B : Skeletons D ds}
    (c : Cuts D H) (_norm : Normalized D ds) (all : ∀ i, i ∈ ns) (full : ∀ i, i ∈ ds)
    (_ne : Nonempty (Direction D.tree)) (_bundles : ∀ i, D.kind i = .P → Cuts.BundleAt D i)
    (_deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (_rigid : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (_simple : ∀ U : Type, ∀ [Fintype U], BiconnectedBoundaries U (Direction C.refineData.tree))
    (nn : ns.Nodup) (nd : ds.Nodup)
    {M : Plane E → Geometry E X}
    (_ht : ∀ G, Embeds H G → Tamassia G (M G))
    (_hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
    (root : N) (j : Addresses N) (t : Addresses E),
    let P := C.cuts c
    let W := C.skeletons all full B
    let v := C.nodes ns
    let every := C.nodes_full all
    let ds' := C.directions ns ds
    let ids := C.addresses j ns nn all
    let n := H.vertices.length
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
        let run := Metering.solve I s order ts
        ∃ work : ℕ, Independent.Pass I W s order v S K (Metering.factor + extra) work ∧
          I.directAttempts W s order v ≤ Outputs.directFactor * (8*n)^4 ∧
          ((work + run.charge + extra*n : ℕ) : ℝ) ≤ cst * (n : ℝ)^(5+ε) ∧
          (∀ i hi d hd b, (I.outgoing W i hi).values (I.incoming s order) d hd b =
            Instructions.read s (I.cache s order) (d,b)) ∧
          ∀ ext : ∀ u ∈ ts, MixedOrders H R v every u,
          run.out = minimum (DrawCost H M) ∧
          (run.out = none ↔ ¬∃ k, DrawCost H M k) ∧
          (∀ k, run.out = some k ↔ DrawCost H M k ∧ ∀ j, DrawCost H M j → k ≤ j) ∧
          (I.program.optimize v every s order ok uniq seen ts c.input
            (z.layout c.input) (MixedOrders.orders ext)).value = run.out) := by
  obtain ⟨cst,nnc,total⟩ := Machine.direct_total hs hk (Metering.factor + extra) pos
  refine ⟨cst,nnc,?_⟩
  intro N E V X D C H _ _ _ _ _ ns ds B c norm all full ne bundles deg rigid simple nn nd
    M ht hc root j t P W v every ds' ids n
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
  obtain ⟨a,mat,small⟩ := Rotations.direct_generate ri deg (Nearest.correct ids t c.input ok seen) orders origin
  let z := (P.supplied_cached s ids t ok seen inc dart ends a mat).setup c.input
  refine ⟨a,z,?_⟩
  intro I run
  have loc := z.direct_located origin
  have lin := W.linear refn.normal c.input (C.nodes_nd nn) every (C.directions_nd nn nd)
    (C.directions_full all full) refn.nonempty deg
  obtain ⟨work,paid,le⟩ := Independent.solve_pass hs hk I W s (up ++ down) v (Metering.factor + extra)
    (Rotations.compact_cache small s (P.flags s ids t ok seen))
  refine ⟨work,paid,I.direct_bounds W s (up ++ down) v loc lin,?_,?_,?_⟩
  · have edges := c.input.part.max_edges deg
    have length : (up ++ down).length ≤ 8*n := by
      rw [p.length_eq]
      exact (Nat.le_add_right _ 6).trans sizes.2.1
    have slots : s.size ≤ 8*n := by rw [size]; exact (Nat.le_add_right _ 6).trans sizes.2.1
    have trials : ts.length ≤ 4*n := by
      have l := congrArg List.length dart
      rw [List.length_map,darts_length] at l
      unfold n
      omega
    have scan : run.charge ≤ Metering.factor * n := Metering.solve_linear I s _ slots length trials
    apply le_trans _ (total I W s (up ++ down) v loc lin)
    apply Nat.cast_le.mpr
    rw [Nat.add_mul,Nat.add_assoc work]
    exact Nat.add_le_add le (Nat.add_le_add_right scan _)
  · exact fun i hi d hd b => I.rigid_rows W i hi s (up ++ down) ok uniq seen d hd b
  intro ext
  have out : run.out = I.solve s (up ++ down) ts := Metering.solve_out I s _ ts
  rw [out]
  exact ⟨rotation_cost c.input z ext ht hc s ok uniq seen,
    rotation_infeasible c.input z ext ht hc s ok uniq seen,
    rotation_optimum c.input z ext ht hc s ok uniq seen,
    (I.program.optimum v every s _ ok uniq seen ts c.input (z.layout c.input)
      (MixedOrders.orders ext)).trans (z.cost c.input ext s ok uniq seen).symm⟩

end ConvexOrthogonal.External
