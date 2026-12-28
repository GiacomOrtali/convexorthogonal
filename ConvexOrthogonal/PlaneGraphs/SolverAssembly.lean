import ConvexOrthogonal.PlaneGraphs.SolverDelivered
import ConvexOrthogonal.PlaneGraphs.SolverBill
import ConvexOrthogonal.PlaneGraphs.TotalTime

/-! §§3.4 and 6. Assemble the two reductions on the DFS trees.
There is no free parameter for the number of local scans. -/
namespace ConvexOrthogonal.Plane.Report
open Flow Network External
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E : Type} [DecidableEq E] {G : Plane E}

structure Domain (G : Plane E) : Prop where
  part : G.Partitions
  rot : G.FollowsRotation
  conn : G.DartConnected
  faces : ∀ q ∈ G.faces, q.2 ≠ []
  degree : ∀ l ∈ G.vertices, 2 ≤ l.length
  deg : ∀ l ∈ G.vertices, l.length ≤ 4
  orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer
  euler : G.vertices.length + G.inner.length = G.edges.length + 1

structure Call (E : Type) where
  P : Request
  before : Tape P.V P.A
  after : Tape P.closed.V P.closed.A
  transfer : (P.A → ℝ) → List (P.closed.A × ℝ)
  prep : ℕ
  answer : Solver → Rounder → ℕ × Option (Output E)
  value : Solver → Rounder → ℝ

namespace Call
variable (c : Call E)

def work (S : Solver) (K : Rounder) := c.prep + (c.answer S K).1

structure Verified (G : Plane E) (outer : Bool) : Prop where
  files : Delivered c.P c.before c.after c.transfer
  input : c.P.Input
  plane : c.P.net.Spherical
  size : c.P.Size G.vertices.length
  correct : ∀ S K, KangPayor K → c.P.Exact (S.output c.P) →
    Correct G outer (c.value S K) (c.answer S K).2
  charge : ∀ S K, (c.answer S K).1 = bill G (c.answer S K).2
  linear : ∀ S K, c.work S K ≤ 30754 * G.vertices.length

end Call

variable (d : Domain G) (I : G.subdivision.Indices)

noncomputable def standard : Call E :=
  let T := dfsTree I d.part d.rot d.conn d.faces d.degree d.orient
  let f := (treeFile I T).split
  ⟨job I T,f.pack,f.circle.pack,f.send,dfsCost I + fileCost I T,
    fun S K => read I (result I T S K),
    fun S K => I.net.value (lift (result I T S K ∘ Sum.inl))⟩

noncomputable def internal : Call E :=
  let T := dfsInnerTree I d.part d.rot d.conn d.faces d.degree d.orient
  let f := (contractFile I T).split
  ⟨innerJob I T,f.pack,f.circle.pack,f.send,dfsInnerCost I + innerFileCost I T,
    fun S K => readInner I (innerResult I T S K),
    fun S K => I.innerNet.value (lift (innerResult I T S K ∘ Sum.inl))⟩

theorem standard_verified : (standard d I).Verified G true := by
  let T := dfsTree I d.part d.rot d.conn d.faces d.degree d.orient
  have ne := d.faces (.O,G.outer) (by simp [faces])
  obtain ⟨a,b,c⟩ := job_spec I T d.part d.rot d.conn d.faces d.degree d.deg d.orient d.euler
  refine ⟨sent I T,a,b,c,fun S K h ok => (th_1_read I d.part d.rot d.conn d.faces
    d.degree d.deg d.orient d.euler T S K h ok).1,fun S K => read_cost I _,?_⟩
  intro S K
  have x := (dfs_cost I d.part d.faces d.deg d.euler).1
  have y := (files_linear I d.part d.deg d.euler ne).1 T
  have z := read_bound I d.part d.deg d.euler ne (result I T S K)
  change dfsCost I + fileCost I T + (read I (result I T S K)).1 ≤ _
  omega

theorem internal_verified : (internal d I).Verified G false := by
  let T := dfsInnerTree I d.part d.rot d.conn d.faces d.degree d.orient
  have ne := d.faces (.O,G.outer) (by simp [faces])
  obtain ⟨a,b,c⟩ := inner_job_spec I T d.part d.rot d.conn d.faces d.degree d.deg d.orient d.euler
  refine ⟨sent_inner I T,a,b,c,fun S K h ok => (th_internal_read I d.part d.rot d.conn d.faces
    d.degree d.deg d.orient d.euler T S K h ok).1,fun S K => inner_cost I _,?_⟩
  intro S K
  have x := (dfs_cost I d.part d.faces d.deg d.euler).2
  have y := (files_linear I d.part d.deg d.euler ne).2 T
  have z := inner_bound I d.part d.deg d.euler ne (innerResult I T S K)
  change dfsInnerCost I + innerFileCost I T + (readInner I (innerResult I T S K)).1 ≤ _
  omega

noncomputable def issue (testOuter : Bool) := if testOuter then standard d I else internal d I

theorem issued (outer : Bool) : (issue d I outer).Verified G outer := by
  cases outer
  · exact internal_verified d I
  · exact standard_verified d I

end ConvexOrthogonal.Plane.Report
