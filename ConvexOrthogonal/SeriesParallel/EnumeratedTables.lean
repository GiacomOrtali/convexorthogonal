import ConvexOrthogonal.SeriesParallel.Enumeration
import ConvexOrthogonal.SeriesParallel.SeriesTable

/-! §§4.1, 4.2, 5.1. No externally supplied exhaustive list of states
is needed for the scans. -/
namespace ConvexOrthogonal
variable {D : Type} [DecidableEq D] {u v w w' : PoleSpec D}

instance : DecidableEq (State u v) :=
  fun x y => decidable_of_iff (StateCode.encode x = StateCode.encode y)
    ⟨fun h => StateCode.encode_injective h,congrArg _⟩

instance : DecidableRel (@State.DominatesState D u v) := by
  intro x y
  unfold State.DominatesState Dominates
  infer_instance

namespace Enumeration

private theorem unique_entries {A : Type} [DecidableEq A] (l : List A) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique_entries _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def all (u v : PoleSpec D) : List (State u v) := (states u v).eraseDups

theorem mem_all (s : State u v) : s ∈ all u v := List.mem_eraseDups.mpr (mem_states s)

theorem nodup (u v : PoleSpec D) : (all u v).Nodup := unique_entries _

theorem length_bound (u v : PoleSpec D) : (all u v).length ≤ StateCode.bound := by
  have hn : ((all u v).map StateCode.encode).Nodup :=
    (nodup u v).map StateCode.encode (fun _ _ h e => h (StateCode.encode_injective e))
  have sub : (all u v).map StateCode.encode ⊆ List.finRange StateCode.bound :=
    fun {_} _ => List.mem_finRange _
  simpa only [List.length_map,List.length_finRange] using hn.length_le_of_subset sub

def relax (C : State u v → Table.Cost) (q : State u v) :=
  Table.scan State.DominatesState C (all u v) q

theorem relax_correct (C : State u v → Table.Cost) (q : State u v) :
    relax C q = State.dominanceTable C q := Table.scan_correct _ mem_all

def series (A : State u w → Table.Cost) (B : State w' v → Table.Cost)
    (s : State u v) : Table.Cost := Series.compute (all u w) (all w' v) A B s

theorem series_exact {E : Type} [DecidableEq E] {u v w w' : PoleSpec (Dart E)}
    (P Q : Item E → Prop) (s : State u v) :
    series (w := w) (w' := w') (Item.table P) (Item.table Q) s =
      Table.exactCost (Table.product (Item.realizes P) (Item.realizes Q)
        (Series.Accepted (w := w) (w' := w'))) (Table.add Item.cost Item.cost) s :=
  Series.compute_exact mem_all mem_all

end Enumeration
end ConvexOrthogonal
