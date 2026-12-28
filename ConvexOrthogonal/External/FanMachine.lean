import ConvexOrthogonal.External.NodeSP
import ConvexOrthogonal.External.FanSP

/-!
§4.5 le:all-tables, th:28. Starting from the original numbered
SP decomposition, perform the fan refinement, build the scatter
arrays, select children and orientations, compute the ordered ports
and generate the trials. The runtime program reads no proof of
existence. The external SPQR order assertion and the geometric
interpretation occur only in correctness proofs. All charges are
record and scan counts in the indexed model of the individual
modules. The original skeleton accessors and input are supplied.
-/
namespace ConvexOrthogonal
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {H : Plane E}

namespace SPQR.Cuts

/-- Retain the numbered nodes for the postorder fuel and the cached
machine. The construction shares the lists of new nodes and wires. -/
structure Compiled {D : Data N E V} {H : Plane E} (c : Cuts D H) where
  nodes : List N
  all : ∀ i, i ∈ nodes
  code : Machine c nodes.length

def Compiled.solve [DecidableEq (Direction D.tree)] [DecidableEq E] {c : Cuts D H}
    (a : Compiled c) (ext : a.code.I.Orders a.nodes a.all H a.code.ts) :=
  a.code.run a.all ext

end SPQR.Cuts

variable (C : Cycles D) [DecidableEq N]
    [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    [DecidableEq E] [DecidableEq V]
    {ns : List N} {ds : List (Direction D.tree)}
    (c : Cuts D H) (norm : Normalized D ds)
    (bundles : ∀ i, D.kind i = .P → Cuts.BundleAt D i)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (all : ∀ i, i ∈ ns) (full : ∀ i, i ∈ ds) (ne : Nonempty (Direction D.tree))
    (nn : ns.Nodup) (nd : ds.Nodup)

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

def SPQR.Cycles.fanMachine (C : Cycles D) [DecidableEq (Direction C.refineData.tree)]
    (c : Cuts D H) (norm : Normalized D ds) (bundles : ∀ i, D.kind i = .P → Cuts.BundleAt D i)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (all : ∀ i, i ∈ ns) (full : ∀ i, i ∈ ds) (ne : Nonempty (Direction D.tree))
    (nn : ns.Nodup) (nd : ds.Nodup) (j : Addresses N) (t : Addresses V) :
    Cuts.Compiled (C.cuts c) :=
  let named := C.nodes ns
  let dirs := C.directions ns ds
  let b := C.nodeIndex j ns nn all dirs (C.directions_full all full)
    (C.directions_ne all full ne)
  let m := (C.cuts c).machine (ns:=named) (ds:=dirs) (C.decomposition norm all full ne bundles)
    deg (fun x => nr x.1) (C.directions_nd nn nd) (C.nodes_full all) b t
  ⟨named,C.nodes_full all,m⟩

namespace External
variable {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))

include ht hc in
theorem sp_compiled (j : Addresses N) (t : Addresses V)
    (hj : j.size = ns.length) (hts : t.size = H.vertices.length) :
    let a := C.fanMachine c norm bundles deg nr all full ne nn nd j t
    let m := a.code
    let b := C.nodeIndex j ns nn all (C.directions ns ds) (C.directions_full all full)
      (C.directions_ne all full ne)
    let P := C.cuts c
    let h := C.decomposition norm all full ne bundles
    let p := P.prepareSP h deg (fun x => nr x.1) (C.directions_nd nn nd) b
    let refs := j.size + a.nodes.length + (C.directions ns ds).length +
      p.records (P.basicAt h deg (fun x => nr x.1)) m.L
    let fee := C.prepareWork j ns ds + p.scans t
    let n := H.vertices.length
    m.L = P.ports ∧
    m.ts.map Trial.dart = darts H.edges ∧
    p.order.Perm (C.directions ns ds) ∧
    (∀ i, (p.t.children i).length ≤ 3) ∧
    (∀ i : Wire C.refineData,
      (Cuts.Candidate.candidates C.refineData (p.t.children i.1)).length ≤ 289) ∧
    refs ≤ 256*n ∧ fee ≤ 330080*n ∧
    ∀ ext : m.I.Orders a.nodes a.all H m.ts,
      let out := a.solve ext
      out.value = minimum (DrawCost H M) ∧
      (out.drawing = none ↔ ¬∃ k, DrawCost H M k) ∧
      (∀ x, out.drawing = some x → x.Optimal H ∧ Geometric x H M ∧
        x.size ≤ 2+26*n ∧ (∀ r ∈ x.data.words, r.2.length ≤ 7) ∧
        x.data.words.length = H.edges.length) ∧
      fee + m.work out ≤ (330080 + Instructions.drawFactor)*n := by
  intro a m b P h p refs fee n
  have sizes := C.linear norm all full ne c nn nd deg
  have edges := c.input.part.max_edges deg
  have init := (C.prepare_linear hj sizes.1 sizes.2.1 edges).2
  obtain ⟨dart,perm,child,choices,records,scans⟩ :=
    P.machine_bounds h deg (fun x => nr x.1) (C.directions_nd nn nd)
      (C.nodes_full all) (C.nodes_nd nn) b t hts
  have base : fee ≤ 330080*n :=
    (Nat.add_le_add init scans).trans (by rw [← Nat.add_mul])
  have storage : refs ≤ 256*n := by
    have r : p.records (P.basicAt h deg (fun x => nr x.1)) m.L ≤ 240*n := records
    have l : a.nodes.length = (C.nodes ns).length := rfl
    unfold refs
    have := sizes.1
    have := sizes.2.1
    have := sizes.2.2.1
    unfold n at *
    omega
  refine ⟨m.eq,dart,perm,child,choices,storage,base,?_⟩
  intro ext out
  obtain ⟨val,bad,opt,steps⟩ := node_program m a.all ht hc (C.nodes_nd nn) deg ext
  refine ⟨val,bad,opt,?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add base steps

end External
end ConvexOrthogonal
