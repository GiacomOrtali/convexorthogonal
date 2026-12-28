import ConvexOrthogonal.GeneralBiconnected.FiniteMixed
import ConvexOrthogonal.External.SPGeometry

/-! §5.6 th:general-variable-embedding. Geometric consequences of
a verified mixed decomposition. The vertex-order hypothesis and
the local catalogue obligations remain visible in every theorem. -/
namespace ConvexOrthogonal.External
open SPQR SPQR.Mixed SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {L : Ports D}
    {H : Plane E} {I : Program D L} {F : Wire D → Region E} {A : Wire D → Frame E → Prop}
    {ts : List (Trial D)} {order : List (Direction D.tree)}
    [DecidableEq (Direction D.tree)] [DecidableEq E]
    (ns : List N) (all : ∀ n, n ∈ ns) (input : Input H) (lay : I.Layout H F A ts)
    (orders : Program.Orders H A ts) (slots : Slots D.tree)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))
include ns all input lay orders ok nd full ht hc

theorem mixed_cost (e : I.Engines) :
    I.run e slots order ts = minimum (DrawCost H M) := by
  rw [Program.run_eq,Program.all_embeddings ns all input lay orders slots ok nd full,familyCost]
  apply congrArg minimum
  funext k
  apply propext
  constructor
  · rintro ⟨G,pg,s,hs,w⟩
    exact ⟨G,pg,s,(criteria (ht _ pg) (hc _ pg) _ true).mpr hs,w⟩
  · rintro ⟨G,pg,s,hs,w⟩
    exact ⟨G,pg,s,(criteria (ht _ pg) (hc _ pg) _ true).mp hs,w⟩

theorem mixed_optimum (e : I.Engines) (k : Nat) :
    I.run e slots order ts = some k ↔ DrawCost H M k ∧ ∀ n, DrawCost H M n → k ≤ n := by
  rw [mixed_cost ns all input lay orders slots ok nd full ht hc,minimum_some]

theorem mixed_infeasible (e : I.Engines) :
    I.run e slots order ts = none ↔ ¬∃ k, DrawCost H M k := by
  rw [mixed_cost ns all input lay orders slots ok nd full ht hc,minimum_none]

end ConvexOrthogonal.External
