import ConvexOrthogonal.SeriesParallel.NodeSearchWork
import ConvexOrthogonal.GeneralBiconnected.CutDecomposition

/-!
§4.5 le:all-tables, th:28. Generate the numbered SP table program
from the actual triangular and parallel skeleton incidences. The
decomposition and the intersection property of the cuts are used
only in proofs of successful tests, not as sources of executable
functions. The input lists contain all nodes and all directions.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq V] [DecidableEq E]
    {ns : List N} {ds : List (Direction D.tree)}
    (c : Cuts D H) (h : Decomposition D ds)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (nd : ds.Nodup) (all : ∀ i, i ∈ ns) (nn : ns.Nodup)

omit [DecidableEq E] [DecidableEq V] in
include c h deg nr in
theorem basicAt : ∀ i, Basic D i := fun i => c.node h deg i (nr _)

omit [DecidableEq E] [DecidableEq V] in
include c h deg nr nd in
theorem star_limit (j : Addresses N) (d : Direction D.tree) :
    (Stars.row j (Stars.gather j ds) d.src).length ≤ 4 :=
  (c.basicAt h deg nr (d,false)).row_bound j nd h.complete

def prepareSP (c : Cuts D H) (h : Decomposition D ds)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (nd : ds.Nodup) (b : NodeIndex D.tree ns.length) : Setup c ns.length :=
  c.setup b ds nd h.complete h.nonempty (c.basicAt h deg nr)

def machine (c : Cuts D H) (h : Decomposition D ds)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (nr : ∀ i, D.kind i ≠ .R)
    (nd : ds.Nodup) (all : ∀ i, i ∈ ns) (b : NodeIndex D.tree ns.length) (j : Addresses V) :
    Machine c ns.length :=
  (c.prepareSP h deg nr nd b).assemble all j (c.basicAt h deg nr)

include nn in
theorem machine_bounds (b : NodeIndex D.tree ns.length) (j : Addresses V)
    (hj : j.size = H.vertices.length) :
    let p := c.prepareSP h deg nr nd b
    let m := c.machine h deg nr nd all b j
    let n := H.vertices.length
    m.ts.map Trial.dart = darts H.edges ∧
    p.order.Perm ds ∧
    (∀ i, (p.t.children i).length ≤ 3) ∧
    (∀ i : Wire D, (Candidate.candidates D (p.t.children i.1)).length ≤ 289) ∧
    p.records (c.basicAt h deg nr) m.L ≤ 240*n ∧
    p.scans j ≤ 330000*n := by
  intro p m n
  have nodes := h.normal.nodes c.input nn all nd h.complete h.nonempty
  have dirs := (h.normal.total c.input nn all nd h.complete h.nonempty deg).1
  have perm := p.perm all nd h.complete
  rw [← perm.length_eq] at dirs
  exact ⟨m.layout.darts,perm,p.degree,
    fun i => Candidate.bound p.t i (c.basicAt h deg nr i),
    p.records_le (c.basicAt h deg nr) deg m.eq nodes dirs,
    p.scans_le j all deg (c.basicAt h deg nr) hj nodes dirs⟩

end ConvexOrthogonal.SPQR.Cuts
