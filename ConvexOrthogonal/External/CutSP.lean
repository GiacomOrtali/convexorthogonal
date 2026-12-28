import ConvexOrthogonal.GeneralBiconnected.CutDecomposition
import ConvexOrthogonal.External.SPGeometry
import ConvexOrthogonal.SeriesParallel.ArrayTotal
import ConvexOrthogonal.SeriesParallel.Optimize

/-! §4 th:28. A pair of sweeps for the labelled two-terminal cuts
of a normalized SP tree. The bound covers the indexed table and
closure scans measured in ArrayTotal, including rejected offers.
The geometric equality also applies to the actual optimal witness,
whose extraction is not charged to this clock. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E]
    {ns : List N} {ds : List (Direction D.tree)} (c : Cuts D H)
    (h : Cuts.Decomposition D ds) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (nr : ∀ i, D.kind i ≠ .R) (all : ∀ n, n ∈ ns) (nn : ns.Nodup) (nd : ds.Nodup)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include h deg nr nn nd ht hc

theorem sp_cut_passes (root : N) (s : Slots D.tree) (size : s.size = ds.length) :
    ∃ (I : Instructions D c.ports) (ts : List (Trial D)) (lay : I.Layout H ts),
      ts.map Trial.dart = darts H.edges ∧
      ∀ ext : I.Orders ns all H ts,
      ∃ (up down : List (Direction D.tree)) (p : (up ++ down).Perm ds)
        (ok : (up ++ down).Pairwise Ready),
        (∀ i ∈ up, ¬i.contains root) ∧ (∀ i ∈ down, i.contains root) ∧
        s.size + 6 ≤ 8*H.vertices.length ∧
        (I.optimize ns all s (up ++ down) ts c.input lay ext ok (p.symm.nodup nd)
          (fun i => p.mem_iff.mpr (h.complete i))).value = minimum (DrawCost H M) ∧
        ∀ mode,
          let run := Meter.solve I s mode (up ++ down) ts
          run.out = I.arraySolve s mode (up ++ down) ts ∧
          run.out = minimum (DrawCost H M) ∧
          run.charge ≤ Meter.coefficient * H.vertices.length ∧
          (∀ n, run.out = some n → n ≤ 7 * H.edges.length ∧ n ≤ 14 * H.vertices.length) ∧
          (∀ i, (Instructions.read s (I.fill s mode (up ++ down)) i).length ≤ StateCode.bound) ∧
          (∀ i q n, (q,some n) ∈ Instructions.read s (I.fill s mode (up ++ down)) i →
            n ≤ 14 * H.vertices.length) := by
  obtain ⟨I,ts,lay⟩ := c.sp h deg nr
  refine ⟨I,ts,lay,lay.darts,?_⟩
  intro ext
  have count := h.normal.nodes c.input nn all nd h.complete h.nonempty
  have ne : ts ≠ [] := by
    have lab := congrArg List.length lay.darts
    rw [List.length_map,darts_length] at lab
    intro eq
    rw [eq,List.length_nil] at lab
    omega
  obtain ⟨up,down,p,a,b,ok,run⟩ :=
    Instructions.indexed_two_passes c.input lay ext nn deg root ds nd h.complete ne s size
  have uniq := p.symm.nodup nd
  have full := fun i => p.mem_iff.mpr (h.complete i)
  have geom : familyCost (Embeds H) = minimum (DrawCost H M) :=
    (Instructions.th_28_cost c.input lay ext ok uniq full false).symm.trans
      (th_28 c.input lay ext ok uniq full ht hc false)
  refine ⟨up,down,p,ok,a,b,?_,(I.th_28 ns all c.input lay ext ok uniq full s).trans geom,?_⟩
  · rw [size]
    exact (h.normal.total c.input nn all nd h.complete h.nonempty deg).1
  intro mode
  exact ⟨(run mode).1,(run mode).2.1.trans geom,(run mode).2.2⟩

end ConvexOrthogonal.External
