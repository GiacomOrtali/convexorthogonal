import ConvexOrthogonal.GeneralBiconnected.CatalogBuilder
import ConvexOrthogonal.GeneralBiconnected.OracleSize

/-! §5.5 le:all-R-outputs. Count every tuple in the assignment
scans of the generated catalogue, including tuples discarded because
a child table lookup fails. -/
namespace ConvexOrthogonal.Oracle
variable {E : Type} [DecidableEq E] {u v : PoleSpec (Dart E)} {q : State u v}

def Arrangement.trials (X : Arrangement q) :=
  let _ := X.eqK
  (X.layout.assignments X.indexed.all).length

theorem Arrangement.trials_le (X : Arrangement q) (hk : X.layout.keys.length ≤ 9) :
    X.trials ≤ StateCode.bound ^ 9 := by
  let _ := X.eqK
  exact X.indexed.constant hk

def Menu.trials (M : Menu q) := (M.choices.map fun j => (M.atChoice j).trials).sum

theorem Menu.bound (M : Menu q)
    (h : ∀ j ∈ M.choices, (M.atChoice j).layout.keys.length ≤ 9) :
    M.trials ≤ M.choices.length * (StateCode.bound ^ 9) := by
  have one (xs : List M.J) (hx : xs ⊆ M.choices) :
      (xs.map fun j => (M.atChoice j).trials).sum ≤ xs.length * (StateCode.bound ^ 9) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ m => hx (List.mem_cons_of_mem _ m)))
        ((M.atChoice j).trials_le (h _ (hx List.mem_cons_self)))
  exact one _ (fun _ m => m)

end ConvexOrthogonal.Oracle

namespace ConvexOrthogonal.SPQR.Mixed.Batch
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} [DecidableEq E]
    (B : Batch J L d q) (sub : Inputs L d)

theorem nine_child (h : B.Nine) :
    ∀ j ∈ (B.catalog.book sub).choices,
      ((B.catalog.book sub).atChoice j).layout.keys.length ≤ 9 := by
  rintro ⟨⟨i,s⟩,ns⟩ hj
  change ((⟨i,s⟩ : B.Key),ns) ∈ (B.catalog.choices.filterMap fun k =>
    ((B.catalog.atIndex k).collect sub).map (fun fees => (k,fees))) at hj
  obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hj
  obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact h i ((B.mem i s).mp hk).1

def factor := ((4^16)^9) * StateCode.bound^9

theorem trials (h : B.Nine) :
    (B.catalog.book sub).trials ≤ B.list.length * factor := by
  have short : (B.catalog.book sub).choices.length ≤ B.catalog.choices.length :=
    List.length_filterMap_le _ _
  rw [factor,← Nat.mul_assoc]
  exact ((B.catalog.book sub).bound (B.nine_child sub h)).trans
    (Nat.mul_le_mul_right _ (short.trans (B.length h)))

end ConvexOrthogonal.SPQR.Mixed.Batch
