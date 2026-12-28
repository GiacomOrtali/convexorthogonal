import ConvexOrthogonal.SeriesParallel.ArrayOrders
import ConvexOrthogonal.SeriesParallel.ArrayRows

/-!
§4.5 le:all-tables. At each gate, bind the child packet references
once, before scanning any states. Each direction stores the two
starting-pole orders in a single packet.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Direction
set_option maxHeartbeats 600000
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} [DecidableEq E]

def gate (g : Gate D L d u v) (mode : Bool)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j) : Run (Rows u v) := by
  cases g with
  | edge => exact rows mode (real mode)
  | series _ p _ =>
    let A := sub p.x p.cx
    let B := sub p.y p.cy
    exact (rows mode (fun s => pair A B (sTest s))).pay .fetch 2
  | both _ p _ =>
    let A := sub p.x p.cx
    let B := sub p.y p.cy
    exact (rows mode (both A B)).pay .fetch 2
  | six _ p _ =>
    let A := sub p.x p.cx
    let B := sub p.y p.cy
    let C := sub p.z p.cz
    exact (rows mode (six A B C)).pay .fetch 3

theorem gate_out (g : Gate D L d u v) (mode : Bool)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j) :
    (gate g mode sub).out = g.step mode sub := by
  cases g <;> simp only [gate,Gate.step,Run.pay_out,rows_out,real_out,series_out,
    both_out,six_out,Plan.finish]

theorem gate_size (g : Gate D L d u v) (mode : Bool)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j) :
    (gate g mode sub).out.length ≤ StateCode.bound := by
  cases g <;> simp only [gate,Run.pay_out] <;> apply rows_size

def gateLimit :=
  rowsLimit (255*(1+2)) + (rowsLimit pairLimit + 2) +
    (rowsLimit bothLimit + 2) + (rowsLimit sixLimit + 3)

theorem gate_bound (g : Gate D L d u v) (mode : Bool)
    {sub : (j : Wire D) → d.Child j.1 → Entry L j}
    (small : ∀ j h, (sub j h).length ≤ StateCode.bound) :
    (gate g mode sub).Limited gateLimit := by
  cases g with
  | edge => exact (rows_bound (real_bound mode) mode).weaken (by unfold gateLimit; omega)
  | series _ p _ =>
    have h (s : State (L p.x).1 (L p.y).2) := pair_bound (small _ p.cx)
      (small _ p.cy) (t:=sTest s) (fun _ _ => tests_bound _)
    exact ((rows_bound h mode).pay .fetch 2).weaken (by unfold gateLimit; omega)
  | both _ p _ =>
    exact ((rows_bound (both_bound (small _ p.cx) (small _ p.cy)) mode).pay .fetch 2).weaken
      (by unfold gateLimit; omega)
  | six _ p _ =>
    exact ((rows_bound (six_bound (small _ p.cx) (small _ p.cy) (small _ p.cz)) mode).pay .fetch 3).weaken
      (by unfold gateLimit; omega)

variable [DecidableEq (Direction D.tree)]

def rule (I : Instructions D L) (mode : Bool) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) : Run (Message L) :=
  let sub : (j : Wire D) → d.Child j.1 → Entry L j :=
    fun j h => Instructions.fetch (incoming j.1 h) j
  Run.both (fun x y => ⟨d,x,y⟩) (gate (I (d,false)) mode sub) (gate (I (d,true)) mode sub)

theorem rule_out (I : Instructions D L) (mode : Bool) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) :
    (rule I mode d incoming).out = I.rule mode d incoming := by
  simp only [rule,Run.both_out,gate_out]
  rfl

def Short (m : Message L) :=
  m.2.1.length ≤ StateCode.bound ∧ m.2.2.length ≤ StateCode.bound

theorem rule_size (I : Instructions D L) (mode : Bool) (d : Direction D.tree)
    (incoming : (j : Direction D.tree) → d.Child j → Message L) :
    Short (rule I mode d incoming).out := ⟨gate_size ..,gate_size ..⟩

omit [DecidableEq E] in
theorem Short.fetch {m : Message L} (h : Short m) (i : Wire D) :
    (Instructions.fetch m i).length ≤ StateCode.bound := by
  obtain ⟨c,x,y⟩ := m
  obtain ⟨d,b⟩ := i
  by_cases e : c = d
  · subst d
    cases b
    · simpa [Instructions.fetch] using h.1
    · simpa [Instructions.fetch] using h.2
  · simp [Instructions.fetch,e]

theorem rule_bound (I : Instructions D L) (mode : Bool)
    {incoming : (j : Direction D.tree) → d.Child j → Message L}
    (small : ∀ j h, Short (incoming j h)) :
    (rule I mode d incoming).Limited (gateLimit + gateLimit) := by
  have good (j : Wire D) (h : d.Child j.1) := (small _ h).fetch j
  exact Run.Limited.both (fun x y => (⟨d,x,y⟩ : Message L))
    (gate_bound (I (d,false)) mode good) (gate_bound (I (d,true)) mode good)

end ConvexOrthogonal.SPQR.Meter
