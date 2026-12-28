import ConvexOrthogonal.PlaneGraphs.SolverInterface
import ConvexOrthogonal.PlaneGraphs.SolverReduction

/-! §§3.4 and 6. The executable input/output adapters are extensionally
the ones in the measured call, for every pair of solver and rounder. -/
namespace ConvexOrthogonal.Plane.Report
open Flow Network External
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E : Type} [DecidableEq E] {G : Plane E}
    (d : Domain G) (a : G.Numbers) (I : G.subdivision.Indices)

structure Call.Matches (c : Call E) (x : Interface E c.P.V c.P.A) : Prop where
  input : x.input = c.before
  rounder : x.rounder = c.after
  transfer : x.transfer = c.transfer
  output : ∀ (S : Solver) (K : Rounder),
    x.decode (K.output c.P.closed (c.P.extend (S.output c.P))) = (c.answer S K).2

theorem standard_matches : (standard d I).Matches (launch a I) := by
  let T := dfsTree I d.part d.rot d.conn d.faces d.degree d.orient
  have eq : file I = treeFile I T := arrayTree_eq I T
  constructor
  · exact congrArg (fun f => f.split.pack) eq
  · exact congrArg (fun f => f.split.circle.pack) eq
  · exact congrArg (fun f => f.split.send) eq
  intro S K
  let w := result I T S K
  exact decoded a I d.part (test G.treeRoot (w ∘ Sum.inr) id (nodes G))
    (Layout.Index.angles (w ∘ Sum.inl))

theorem internal_matches : (internal d I).Matches (launchInner a I) := by
  let T := dfsInnerTree I d.part d.rot d.conn d.faces d.degree d.orient
  have eq : innerFile I = contractFile I T := arrayContract_eq I T
  constructor
  · exact congrArg (fun f => f.split.pack) eq
  · exact congrArg (fun f => f.split.circle.pack) eq
  · exact congrArg (fun f => f.split.send) eq
  intro S K
  let w := innerResult I T S K
  exact decoded a I d.part (test (innerRoot I) (w ∘ Sum.inr) I.identify (nodes G))
    (I.innerAngles (w ∘ Sum.inl))

def adapter (outer : Bool) :
    Interface E (run d a outer).P.V (run d a outer).P.A := by
  cases outer
  · exact launchInner a (indices d a)
  · exact launch a (indices d a)

theorem adapter_matches (outer : Bool) : (run d a outer).Matches (adapter d a outer) := by
  cases outer
  · exact internal_matches d a (indices d a)
  · exact standard_matches d a (indices d a)

def overhead := indexing d a + flagWork (indices d a) + vectorWork G

theorem overhead_bound : overhead d a ≤ 2786*G.vertices.length := by
  have i := indexLinear d.part d.outer a (indices d a) d.deg d.euler
  have v := vector_bound d.part d.deg
  unfold overhead indexing
  omega

theorem linear (outer : Bool) (S : Solver) (K : Rounder) :
    overhead d a + (run d a outer).work S K ≤ 33540 * G.vertices.length := by
  have := overhead_bound d a
  have := (computed d a outer).linear S K
  omega

end ConvexOrthogonal.Plane.Report
