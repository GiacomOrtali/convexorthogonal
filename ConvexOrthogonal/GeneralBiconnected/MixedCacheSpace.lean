import ConvexOrthogonal.GeneralBiconnected.MixedArrayMeter
import ConvexOrthogonal.SeriesParallel.ArrayEvents

/-!
§5.6 th:general-variable-embedding. Charge the actual cache of
pairs of tables, including empty slots. The bound holds on every
prefix. One record here stores one state and its value, or a single
slot. Space for the rigid board and transient internal data of the
rigid scans is separate. State enumeration is billed explicitly.
-/
namespace ConvexOrthogonal.SPQR.Mixed.Metering
open Meter Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    {K : N → Type} [∀ i, DecidableEq (K i)] [DecidableEq (Direction D.tree)] [DecidableEq E]

def entries : Option (Message L) → Nat
  | none => 0
  | some m => m.2.1.length + m.2.2.length

def records (a : Cache L) := a.size + (a.toList.map entries).sum

variable (I : Machine K D L) (s : Slots D.tree) (ds : List (Direction D.tree))

theorem stored (m : Message L) (hit : some m ∈ (I.cache s ds).toList) : Short m := by
  induction ds using List.reverseRecOn with
  | nil =>
    change some m ∈ (Array.replicate s.size (none : Option (Message L))).toList at hit
    simp at hit
  | append_singleton ds d ih =>
    have step : I.cache s (ds ++ [d]) = s.put I.rule (initial L) (I.cache s ds) d := by
      rw [Machine.cache,Slots.execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
    rw [step,Slots.put,Array.toList_setIfInBounds] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | new
    · exact ih old
    have eq := Option.some.inj new
    rw [eq,← rule_out]
    exact rule_size ..

theorem records_le :
    records (I.cache s ds) ≤ s.size * (1 + 2 * StateCode.bound) := by
  have aux (l : List (Option (Message L)))
      (ok : ∀ m, some m ∈ l → Short m) :
      (l.map entries).sum ≤ l.length * (2 * StateCode.bound) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply Nat.add_le_add (ih (fun m h => ok m (List.mem_cons_of_mem _ h)))
      cases x with
      | none => exact Nat.zero_le _
      | some m =>
        rw [entries,Nat.two_mul]
        have h := ok m List.mem_cons_self
        exact Nat.add_le_add h.1 h.2
  have h := aux _ (stored I s ds)
  rw [Array.length_toList,(cache_valid I s ds).1] at h
  rw [records,(cache_valid I s ds).1,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.le_refl _) h

def basicFactor := (8 + 8 * updateLimit) + 4 * trialLimit

def factor := (events.length + generateLimit) * basicFactor

theorem solve_linear {n : Nat} {ts : List (Trial D)}
    (array : s.size ≤ 8*n) (passes : ds.length ≤ 8*n) (roots : ts.length ≤ 4*n) :
    (solve I s ds ts).charge ≤ factor*n := by
  have bound : (solve I s ds ts).Limited (basicFactor*n) := by
    apply (solve_bound I s ds ts).weaken
    rw [basicFactor,Nat.add_mul,Nat.add_mul,Nat.mul_right_comm 8 updateLimit,
      Nat.mul_right_comm 4 trialLimit]
    exact Nat.add_le_add (Nat.add_le_add array (Nat.mul_le_mul_right _ passes))
      (Nat.mul_le_mul_right _ roots)
  rw [factor,Nat.mul_assoc]
  exact bound.charge

end ConvexOrthogonal.SPQR.Mixed.Metering
