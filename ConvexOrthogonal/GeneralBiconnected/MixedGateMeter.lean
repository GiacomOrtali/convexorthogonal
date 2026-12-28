import ConvexOrthogonal.GeneralBiconnected.StreamingCache
import ConvexOrthogonal.SeriesParallel.ArrayGates

/-!
§5.6 th:general-variable-embedding. Count basic gates in the mixed
program, including the dominance scan at every retained state and
the probes into the actual incoming tables. At R nodes count the
state enumeration, retention checks, retained queries and writing
and stripping their certificates. The *inside* of each rigid query
is charged separately on the two boards by the fleet analysis.
-/
namespace ConvexOrthogonal.SPQR.Mixed.Metering
open Meter Direction
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} [DecidableEq E] [DecidableEq J]

def rigid (S : Scripts J L d u v) (sub : Inputs L d) : Run (Rows u v) :=
  let keys := Enumeration.all u v
  let chosen := keys.filter (Rows.keep true)
  let data := Scripts.saved S sub
  let fee := ((Run.pure (Scripts.readBack data)).pay .enumerate).pay .keep
    (keys.length + chosen.length)
  (fee.pay .active chosen.length).pay .row (2*data.length)

def rigidLimit := 1 + (StateCode.bound + StateCode.bound) + StateCode.bound + 2*StateCode.bound

theorem rigid_bound (S : Scripts J L d u v) (sub : Inputs L d) :
    (rigid S sub).Limited rigidLimit := by
  let xs := Enumeration.all u v
  have n : xs.length ≤ StateCode.bound := Enumeration.length_bound _ _
  have m := Nat.le_trans (List.length_filter_le (Rows.keep true) _) n
  let steps := ((((Run.free (Scripts.readBack (Scripts.saved S sub))).pay .enumerate).pay
    .keep (xs.length + (xs.filter (Rows.keep true)).length)).pay
      .active (xs.filter (Rows.keep true)).length).pay .row (2*(Scripts.saved S sub).length)
  exact steps.weaken (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_refl _) (Nat.add_le_add n m)) m) (Nat.mul_le_mul_left _ (Scripts.saved_size S sub)))

def answer (a : Generator J L d u v) (sub : Inputs L d) : Run (Rows u v) :=
  match a with
  | .basic g => Meter.gate g true sub
  | .rigid _ S => rigid S sub

theorem answer_out (a : Generator J L d u v) (sub : Inputs L d) :
    (answer a sub).out = a.answer sub := by
  cases a with
  | basic => exact Meter.gate_out ..
  | rigid => rfl

theorem answer_size (a : Generator J L d u v) (sub : Inputs L d) :
    (answer a sub).out.length ≤ StateCode.bound := by
  cases a with
  | basic => exact Meter.gate_size ..
  | rigid _ S =>
    change (Scripts.readBack (Scripts.saved S sub)).length ≤ _
    rw [Scripts.readBack,List.length_map]
    exact Scripts.saved_size S sub

def answerLimit := Meter.gateLimit + rigidLimit

theorem answer_bound (a : Generator J L d u v) {sub : Inputs L d}
    (small : ∀ i h, (sub i h).length ≤ StateCode.bound) :
    (answer a sub).Limited answerLimit := by
  cases a with
  | basic g => exact (Meter.gate_bound g true small).weaken (Nat.le_add_right _ _)
  | rigid _ S => exact (rigid_bound S sub).weaken (Nat.le_add_left _ _)

variable {K : N → Type} [∀ i, DecidableEq (K i)] [DecidableEq (Direction D.tree)]

def rule (I : Machine K D L) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) : Run (Message L) :=
  let sub : Inputs L d := fun j h => Instructions.fetch (incoming j.1 h) j
  Run.both (fun x y => ⟨d,x,y⟩) (answer (I (d,false)) sub) (answer (I (d,true)) sub)

theorem rule_out (I : Machine K D L) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) :
    (rule I d incoming).out = I.rule d incoming := by
  simp only [rule,Run.both_out,answer_out]
  rfl

theorem rule_size (I : Machine K D L) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) :
    Short (rule I d incoming).out := ⟨answer_size ..,answer_size ..⟩

theorem rule_bound (I : Machine K D L)
    {incoming : (j : Direction D.tree) → d.Child j → Message L}
    (small : ∀ j h, Short (incoming j h)) :
    (rule I d incoming).Limited (answerLimit + answerLimit) := by
  have good (j : Wire D) (h : d.Child j.1) := (small _ h).fetch j
  exact Run.Limited.both (fun x y => (⟨d,x,y⟩ : Message L))
    (answer_bound (I (d,false)) good) (answer_bound (I (d,true)) good)

end ConvexOrthogonal.SPQR.Mixed.Metering
