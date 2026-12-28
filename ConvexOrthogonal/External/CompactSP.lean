import ConvexOrthogonal.External.CutSP
import ConvexOrthogonal.GeneralBiconnected.CutBudget
import ConvexOrthogonal.SeriesParallel.CompactTotal

/-! §4 th:28. A single computed depth-first order for the two
pole lists and the exact array solver with compact recovery. The
first bound counts the distribution and port scans. The second
also includes the value phase and compact selection. Node numbers,
anchors, and a normalized decomposition are supplied. Production of
the gates is existential. Decoding the selected records into plain
lists is correct but is not charged here. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq V]
    {ns : List N} {ds : List (Direction D.tree)} (c : Cuts D H)
    (h : Cuts.Decomposition D ds) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (nr : ∀ i, D.kind i ≠ .R) (all : ∀ n, n ∈ ns) (nn : ns.Nodup) (nd : ds.Nodup)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include h deg nr nn nd ht hc
set_option maxHeartbeats 1500000

theorem sp_compact (b : NodeIndex D.tree ns.length) (j : Addresses V)
    (hj : j.size = H.vertices.length) :
    ∃ (I : Instructions D c.ports) (r : Trial D) (rs : List (Trial D))
      (lay : I.Layout H (r :: rs)),
      let t := I.traversal
      let s := b.slots t I.bounded
      let order := t.order (ns.length+1) r.wire.1
      let ts := r :: rs
      let n := H.vertices.length
      let part := Cuts.charges D H j t s order
      let ports := Cuts.table j t s c all (t.sweeps _ _).1 (t.sweeps _ _).2.1 (t.full all r.leaf)
      ts.map Trial.dart = darts H.edges ∧
      (∀ i, WireCache.read s ports i = some (c.ports i)) ∧ part ≤ 3417*n ∧
      ∀ ext : I.Orders ns all H ts,
        let out := I.compact ns all b ts c.input lay ext
        out.value = minimum (DrawCost H M) ∧ out.decode.value = out.value ∧
        part + (I.dfsWork b false ts + I.second b ts out.value + out.debit) ≤
          (3417 + Instructions.compactFactor)*n ∧
        out.visits ≤ 4*n ∧ out.labels.Nodup ∧ (out.value ≠ none → out.labels.Perm H.edges) ∧
        ∀ mode, I.dfsSolve b mode ts = out.value ∧
          I.dfsWork b mode ts ≤ Meter.directFactor*n := by
  obtain ⟨I,ts,lay⟩ := c.sp h deg nr
  have count := h.normal.nodes c.input nn all nd h.complete h.nonempty
  have m := c.input.part.max_edges deg
  cases ts with
  | nil =>
    have lab := congrArg List.length lay.darts
    rw [List.length_map,darts_length,List.length_nil] at lab
    omega
  | cons r rs =>
    let t := I.traversal
    let s := b.slots t I.bounded
    let order := t.order (ns.length+1) r.wire.1
    have ok : order.Pairwise Ready := (t.sweeps _ _).1
    have nodup : order.Nodup := (t.sweeps _ _).2.1
    have full : ∀ i, i ∈ order := t.full all r.leaf
    have work := Cuts.linear j t s all ok nodup full deg c I.bounded
    have len := I.linear_writes ns all r c.input deg nn order nodup
    have size : s.size = 4*ns.length := rfl
    have upper : Cuts.charges D H j t s order ≤ 3417*H.vertices.length := by omega
    refine ⟨I,r,rs,lay,lay.darts,Cuts.table_eq j t s c all ok nodup full,upper,?_⟩
    intro ext out
    obtain ⟨cost,_,lim,v,unique,labels⟩ :=
      Instructions.compact_scans all b c.input lay ext nn deg
    have geom : familyCost (Embeds H) = minimum (DrawCost H M) :=
      (Instructions.th_28_cost c.input lay ext ok nodup full false).symm.trans
        (th_28 c.input lay ext ok nodup full ht hc false)
    refine ⟨cost.trans geom,out.decoded,?_,v,unique,labels,?_⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add upper lim
    intro mode
    exact ⟨(Instructions.dfs_cost c.input lay ext b mode).trans cost.symm,
      Instructions.dfs_work c.input lay all nn deg b mode⟩

end ConvexOrthogonal.External
