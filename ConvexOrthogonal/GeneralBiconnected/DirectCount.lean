import ConvexOrthogonal.GeneralBiconnected.QueryChargeAttempts

/-! §5.4 th:general-variable-embedding. Count independent choices.
A single reference edge permits at most cubic many subsets, even if
the relevant facial walk includes every dart of the skeleton. The
bound includes the rejected patterns, port tuples, missing quotations
and assignments with an infinite child entry. -/
namespace ConvexOrthogonal
open Finset MessageBounds

namespace Plane
variable {E J : Type} [DecidableEq E] [DecidableEq J] {W : Plane E}

theorem OnSide.direct {e : E} {xs : List J} (h : W.OnSide e xs) (p : W.Partitions) :
    (choices xs.toFinset).card ≤ 32 * W.edges.length ^ 3 := by
  obtain ⟨f,hf,_,_,_,lt⟩ := h
  have sub (ls : List (List (Dart E))) (m : f ∈ ls) : f.length ≤ ls.flatten.length := by
    induction ls with
    | nil => contradiction
    | cons l ls ih =>
      rw [List.flatten_cons,List.length_append]
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_add_right _ _
      · exact (ih m).trans (Nat.le_add_left _ _)
  have size := sub _ (List.mem_toFinset.mp hf)
  rw [p.walks.length_eq,darts_length] at size
  have bound := lt.trans_le ((List.toFinset_card_le _).trans size)
  rw [choices_card]
  calc
    _ ≤ ∑ _j ∈ range 4, (2 * W.edges.length)^3 := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left bound.le j).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

end Plane

namespace SPQR.Mixed
open Table
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {W : Plane (Direction D.tree)}
    [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq J]

namespace Scripts
variable (S : Scripts J L d u v) (sub : Inputs L d)

def directAt (q : State u v) :=
  1 + if h : q.retain = true then (S q (q.retain_iff.mp h)).attempts sub else 0

def directAttempts := ((Enumeration.all u v).map (directAt S sub)).sum

def directFactor := StateCode.bound * (1 + 64 * Schemes.attemptBound)

omit [DecidableEq (Direction D.tree)] in
theorem trials_le_direct : trials S sub ≤ directAttempts S sub := by
  have step (q : State u v) : calls S sub q ≤ directAt S sub q := by
    unfold calls directAt
    split
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  unfold trials directAttempts
  generalize Enumeration.all u v = qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (step q) ih
    · exact ih.trans (Nat.le_add_left _ _)

theorem direct_le (p : W.Partitions) (loc : Located S W) (mem : d ∈ W.edges) :
    directAttempts S sub ≤ directFactor * W.edges.length^3 := by
  let k := (1 + 64 * Schemes.attemptBound) * W.edges.length^3
  have pos : 1 ≤ W.edges.length^3 :=
    Nat.one_le_pow _ _ (List.length_pos_of_mem mem)
  have one (q : State u v) : directAt S sub q ≤ k := by
    unfold directAt k
    rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_comm Schemes.attemptBound,← Nat.mul_assoc]
    apply Nat.add_le_add pos
    split
    next h =>
      let r := q.retain_iff.mp h
      have le (b : Bool) : (S q r).count b ≤ 32 * W.edges.length^3 := by
        by_cases ii : q.kind = .II
        · rw [(S q r).count_ii ii]; omega
        exact (loc.side q r ii b).direct p
      have both := Nat.add_le_add (le false) (le true)
      rw [← Nat.add_mul] at both
      exact ((S q r).attempts_le (loc.distinct q r) (loc.small q r) sub).trans
        (Nat.mul_le_mul_right _ both)
    next => exact Nat.zero_le _
  have aux (qs : List (State u v)) : (qs.map (directAt S sub)).sum ≤ qs.length * k := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (one q)
  rw [directFactor,Nat.mul_assoc]
  exact (aux _).trans (Nat.mul_le_mul_right k (Enumeration.length_bound _ _))

end Scripts

namespace Outputs
variable (O : Outputs J L W) (sub : ∀ d : Direction D.tree, Inputs L d)

def directBranches (d : Direction D.tree) : Nat :=
  if hd : d ∈ W.edges then
    Scripts.directAttempts (O.scripts d hd false) (sub d) +
    Scripts.directAttempts (O.scripts d hd true) (sub d)
  else 0

def directAttempts := ∑ d ∈ W.edges.toFinset, O.directBranches sub d

def directFactor := 2 * Scripts.directFactor

theorem trials_le_direct : O.trials sub ≤ O.directAttempts sub := by
  apply sum_le_sum
  intro d hd
  have mem := List.mem_toFinset.mp hd
  rw [count,dite_eq_left mem,directBranches,dite_eq_left mem]
  exact Nat.add_le_add (Scripts.trials_le_direct _ _) (Scripts.trials_le_direct _ _)

theorem direct_le (p : W.Partitions) (loc : O.Located) :
    O.directAttempts sub ≤ directFactor * W.edges.length^4 := by
  have work (d) (hd : d ∈ W.edges.toFinset) :
      O.directBranches sub d ≤ directFactor * W.edges.length^3 := by
    have mem := List.mem_toFinset.mp hd
    rw [directBranches,dite_eq_left mem,directFactor,two_mul,add_mul]
    exact Nat.add_le_add (Scripts.direct_le _ _ p (loc _ mem false) mem)
      (Scripts.direct_le _ _ p (loc _ mem true) mem)
  refine (sum_le_sum work).trans ?_
  rw [sum_const,smul_eq_mul,List.toFinset_card_of_nodup p.unique,pow_succ W.edges.length 3,
    ← Nat.mul_assoc directFactor (W.edges.length^3),Nat.mul_comm W.edges.length]

end Outputs
end SPQR.Mixed
end ConvexOrthogonal
