import ConvexOrthogonal.GeneralBiconnected.RWeights
import ConvexOrthogonal.GeneralBiconnected.PatternList
import ConvexOrthogonal.GeneralBiconnected.RigidProgram

/-! §5.5. All retained states for one pole order at one skeleton
edge. The children accessed are the same ones as for the cost scan. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {W : Plane (Direction D.tree)}

abbrev Scripts (J : Type) (L : SPQR.Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E)) :=
  ∀ q : State u v, q.ThreeCapState → Schemes J L d q

namespace Scripts
variable [DecidableEq J] (S : Scripts J L d u v)

structure Located [DecidableEq (Direction D.tree)] (W : Plane (Direction D.tree)) : Prop where
  distinct : ∀ q h, (S q h).Distinct
  small : ∀ q h, (S q h).SmallBatches
  side : ∀ q h, q.kind ≠ .II → ∀ b, W.OnSide d ((S q h).candidates b)

variable [DecidableEq E]

def rigid : Rigid L d u v := fun q h => (S q h).batch.catalog

def engines : Rigid.Engines (rigid S) := fun q h => (S q h).batch.engines

def run (sub : Inputs L d) : Rows u v := Rigid.run (rigid S) (engines S) sub

theorem closed {F : Wire D → Region E} {P : Region E} {x y : V}
    (portU : Lens.AtPort D d.src d.dst x u) (portV : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (data : SideData D d u v P) (covers : ∀ q h, (S q h).Covers F P)
    {sub : Inputs L d} (ok : CorrectIn F sub) :
    Closed (Item.table P.items) (Rows.read (run S sub)) := by
  rw [run,Rigid.run_eq]
  exact Rigid.closed _ (fun q h => ((S q h).static (covers q h)).fits data portU portV ne) ok

def calls (sub : Inputs L d) (q : State u v) :=
  if h : q.retain = true then (((S q (q.retain_iff.mp h)).batch.catalog).book sub).trials else 0

def trials (sub : Inputs L d) :=
  (((Enumeration.all u v).filter (Rows.keep true)).map (calls S sub)).sum

def factor := 2 * StateCode.bound * Batch.factor

variable [DecidableEq (Direction D.tree)]

theorem calls_le (loc : Located S W) (sub : Inputs L d) (q : State u v) :
    calls S sub q ≤ ((1 + W.exceptions d) + (1 + W.exceptions d)) * Batch.factor := by
  unfold calls
  split
  next h =>
    let k := q.retain_iff.mp h
    have le (b : Bool) : (S q k).count b ≤ 1 + W.exceptions d := by
      by_cases ii : q.kind = .II
      · rw [(S q k).count_ii ii]; omega
      exact Nat.le_trans (loc.side q k ii b).bound (Nat.le_add_left _ _)
    exact ((S q k).trials (loc.distinct q k) (loc.small q k) sub).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add (le _) (le _)))
  next => exact Nat.zero_le _

theorem trials_le (loc : Located S W) (sub : Inputs L d) :
    trials S sub ≤ factor * (1 + W.exceptions d) := by
  let k := ((1 + W.exceptions d) + (1 + W.exceptions d)) * Batch.factor
  have aux (qs : List (State u v)) : (qs.map (calls S sub)).sum ≤ qs.length * k := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (calls_le S loc sub q)
  have size := (List.length_filter_le (Rows.keep true) (Enumeration.all u v)).trans
    (Enumeration.length_bound _ _)
  exact (aux _).trans ((Nat.mul_le_mul_right k size).trans (by unfold k factor; exact le_of_eq (by ring)))

end Scripts
end ConvexOrthogonal.SPQR.Mixed
