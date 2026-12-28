import ConvexOrthogonal.GeneralBiconnected.MixedGateMeter
import ConvexOrthogonal.SeriesParallel.ArrayWork

/-!
§5.6 th:general-variable-embedding. Measure the complete array
pass and all real roots. The mixed program may combine R and basic
children in any order. The bound on each packet remains true at
every intermediate cache, even before a dependency-valid schedule
is imposed. Only work internal to a rigid query is excluded here.
-/
namespace ConvexOrthogonal.SPQR.Mixed.Metering
open Meter Direction Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

variable {K : N → Type} [∀ i, DecidableEq (K i)] (I : Machine K D L) (s : Slots D.tree)
    (a : Cache L) (d : Direction D.tree) (ds : List (Direction D.tree))

def put :=
  let step := rule I d (fun i _ => s.get (initial L) a i)
  (step.map (fun v => a.setIfInBounds (s.index d) (some v))).pay .store

def pass : Cache L → List (Direction D.tree) → Run (Cache L)
  | a, [] => Run.pure a
  | a, d :: ds => (put I s a d).bind fun b => pass b ds

def fill (order : List (Direction D.tree)) :=
  ((Run.pure (Array.replicate s.size (none : Option (Message L)))).pay .allocate s.size).bind
    fun a => pass I s a order

theorem put_out : (put I s a d).out = s.put I.rule (initial L) a d := by
  rw [put,Run.pay_out,Run.map_out,rule_out]
  rfl

theorem pass_out :
    (pass I s a ds).out = ds.foldl (s.put I.rule (initial L)) a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => rw [pass,Run.bind_out,put_out,ih,List.foldl_cons]

theorem fill_out : (fill I s ds).out = I.cache s ds := by
  rw [fill,Run.bind_out,pass_out]
  rfl

def updateLimit := answerLimit + answerLimit + 1

variable {a}

theorem put_bound (h : Valid s a) :
    Valid s (put I s a d).out ∧ (put I s a d).Limited updateLimit := by
  constructor
  · rw [put_out]
    constructor
    · rw [Slots.put,Array.size_setIfInBounds,h.1]
    intro i
    rw [s.get_put _ _ h.1,write]
    split
    · rw [← rule_out]
      exact rule_size ..
    · exact h.2 _
  · exact ((rule_bound _ (fun j _ => h.2 j)).map _).pay .store

theorem pass_bound (h : Valid s a) :
    Valid s (pass I s a ds).out ∧
      (pass I s a ds).Limited (ds.length * updateLimit) := by
  induction ds generalizing a with
  | nil => exact ⟨h,(Run.free _).weaken (Nat.zero_le _)⟩
  | cons d ds ih =>
    obtain ⟨valid,cost⟩ := put_bound I s d h
    obtain ⟨next,rest⟩ := ih valid
    rw [pass,List.length_cons,Nat.succ_mul,Nat.add_comm _ updateLimit]
    exact ⟨next,cost.bind rest⟩

theorem fill_bound :
    Valid s (fill I s ds).out ∧
      (fill I s ds).Limited (s.size + ds.length * updateLimit) := by
  obtain ⟨valid,cost⟩ := pass_bound I s ds (initial_ok s)
  unfold fill
  refine ⟨valid,?_⟩
  apply Run.Limited.bind
  · exact ((Run.free _).pay .allocate _).weaken (by omega)
  · exact cost

def solve (ts : List (Trial D)) :=
  (fill I s ds).bind fun cache => Run.winner ts (Meter.trial s true cache)

theorem solve_out (ts : List (Trial D)) : (solve I s ds ts).out = I.solve s ds ts := by
  rw [solve,Run.bind_out,fill_out,Run.winner_out]
  unfold Machine.solve
  apply congrArg (best ts)
  funext t
  rw [Meter.trial,Run.pay_out,Meter.closure_out]
  rfl

theorem solve_bound (ts : List (Trial D)) :
    (solve I s ds ts).Limited
      (s.size + ds.length * updateLimit + ts.length * trialLimit) := by
  obtain ⟨valid,cost⟩ := fill_bound I s ds
  apply Run.Limited.bind cost
  exact Run.limited_winner (fun t _ => Meter.trial_bound s true valid t) (Nat.le_refl _)

theorem cache_valid : Valid s (I.cache s ds) :=
  (fill_out I s ds) ▸ (fill_bound I s ds).1

theorem read_length (i : Wire D) :
    (Instructions.read s (I.cache s ds) i).length ≤ StateCode.bound :=
  ((cache_valid I s ds).2 _).fetch i

end ConvexOrthogonal.SPQR.Mixed.Metering
