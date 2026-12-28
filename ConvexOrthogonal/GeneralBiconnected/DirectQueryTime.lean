import ConvexOrthogonal.GeneralBiconnected.DirectQuerySolver
import ConvexOrthogonal.GeneralBiconnected.DirectCountExecuted

/-! §5.4. Apply the cost bound to the execution returning the
actual candidate value, including rejected choices. -/
namespace ConvexOrthogonal.Common.Choice
open External Table
variable {D : Type} {G : Choice D} {S : Solver} {K : Rounder} {m t : ℕ} {x : Cost}

theorem DirectAnswer.time (h : G.DirectAnswer S K m t x) (hs : VanDenBrand S) (hk : KangPayor K) :
    t ≤ SPQR.Mixed.Machine.componentTime S K (1000*m) := by
  rcases h.2.2.2 with ⟨_,rfl,_⟩ | ⟨_,I,r,_,_,run,_⟩
  · exact Nat.zero_le _
  · exact run.time hs hk h.2.2.1

end ConvexOrthogonal.Common.Choice
