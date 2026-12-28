import ConvexOrthogonal.SeriesParallel.CompactDebits
import ConvexOrthogonal.SeriesParallel.CompactTrial

/-!
§4.5 le:all-tables, co:closure and th:28. A single bound on finite
scan charges including compact reconstruction. The ordinary cost
phase, first-tie scan over trials, and compact replay are charged
separately. For successful trials the closing step includes the
second active-set selection and the selected word and state scans.

The output of this bound is the compact representation, sufficient
to obtain a certified optimal solution. The separate decoder to plain
lists can revisit child planes. The theorem does not assign that
decoder a linear time bound.
-/
namespace ConvexOrthogonal
open SPQR SPQR.Meter Plane Plane.Removal Table Join
variable {E : Type} {H : Plane E} {n : Nat} [DecidableEq E]

namespace Recover.Compact
open Choice

def recordFee :=
  gateFee + rate*(Closing.selectLimit (255*(1+2)) projectionLimit) +
  rate*(255*(1+1)) + rate*projectScanLimit + 12

namespace Certificate
variable (c : Certificate H n)

noncomputable def debit :=
  c.tree.debit +
    ((Closing.select Meter.edge (projection false c.tree.cached) n).addressed +
      (edgeScan c.d (key (edgeWords c.d c.w)) c.w.length).addressed +
      (projectScan c.tree.cached c.a (c.s.L,c.s.R) c.m).addressed + 12)

set_option maxHeartbeats 600000 in
theorem debit_le : c.debit ≤ recordFee * c.visits := by
  rw [debit,visits,Nat.mul_add,Nat.mul_one,Nat.add_comm recordFee]
  apply Nat.add_le_add
  · exact Nat.le_trans c.tree.debit_le (Nat.mul_le_mul_right _ (by unfold recordFee; omega))
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Closing.select_bound edge_bound (projection_bound c.tree.cached_size false)).addressed
    (edgeScan_bound _ _ _).addressed) (projectScan_bound c.tree.cached_size _ _ _).addressed)
    (Nat.le_refl _))
  unfold recordFee rate
  omega

end Certificate
end Recover.Compact

namespace SPQR.Instructions
open Recover.Compact Direction

noncomputable def CompactResult.debit : CompactResult H → Nat
  | .impossible _ => 0
  | .optimal _ c _ => c.debit

theorem CompactResult.debit_le (x : CompactResult H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    x.debit ≤ (recordFee*4) * H.vertices.length := by
  rw [Nat.mul_assoc]
  cases x with
  | impossible => exact Nat.zero_le _
  | optimal _ c _ => exact Nat.le_trans c.debit_le (Nat.mul_le_mul_left _ (c.visits_le deg).2)

variable {N V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] {ns : List N} {ts : List (Trial D)}

/-- Charge the successful branch for its first-tie scan on the
same cache. The expression for its contents is shared in compact. -/
def second (I : Instructions D L) (b : NodeIndex D.tree n)
    (ts : List (Trial D)) (ans : Cost) :=
  match ts,ans with
  | t :: _, some m =>
    let ds := I.traversal.order (n+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    (rootScan s (I.fill s false ds) m ts).addressed
  | _, _ => 0

theorem second_le {I : Instructions D L} (b : NodeIndex D.tree n) (ans : Cost)
    (input : Input H) (lay : I.Layout H ts) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    I.second b ts ans ≤ rootFactor * H.vertices.length := by
  cases ts with
  | nil => cases ans <;> exact Nat.zero_le _
  | cons t ts =>
    cases ans with
    | none => exact Nat.zero_le _
    | some m =>
      exact rootScan_linear input lay deg (b.slots I.traversal I.bounded)
        (I.traversal.order (n+1) t.wire.1) m

def compactFactor := directFactor + rootFactor + recordFee*4

theorem compact_scans {I : Instructions D L} (all : ∀ i, i ∈ ns)
    (b : NodeIndex D.tree ns.length) (input : Input H) (lay : I.Layout H ts)
    (ext : I.Orders ns all H ts) (nn : ns.Nodup)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    let out := I.compact ns all b ts input lay ext
    out.value = familyCost (Embeds H) ∧ out.decode.value = I.dfsSolve b false ts ∧
    I.dfsWork b false ts + I.second b ts out.value + out.debit ≤ compactFactor * H.vertices.length ∧
    out.visits ≤ 4*H.vertices.length ∧ out.labels.Nodup ∧
    (out.value ≠ none → out.labels.Perm H.edges) := by
  let out := I.compact ns all b ts input lay ext
  obtain ⟨opt,e,c,_,v⟩ := I.compact_correct ns all b ts input lay ext nn deg
  refine ⟨opt,e,?_,v⟩
  rw [compactFactor,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add c (second_le b out.value input lay deg)) (out.debit_le deg)

end SPQR.Instructions
end ConvexOrthogonal
