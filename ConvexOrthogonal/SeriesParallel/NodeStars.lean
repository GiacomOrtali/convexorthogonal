import ConvexOrthogonal.GeneralBiconnected.CutTriangle
import ConvexOrthogonal.SeriesParallel.NodeTrials

/-!
§4.5 le:all-tables, th:28. Scatter directed tree edges into incoming
adjacency lists. At a binary S, parallel or real node the complete
list has length at most four, including the edge omitted by the
child traversal. No order on the supplied incidence list is needed.
-/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {T : Tree N} {D : Data N E V}

namespace Stars
abbrev Rows (T : Tree N) := Array (Option (List (Direction T)))

variable (j : Addresses N)

def row (a : Rows T) (x : N) := (j.get a x).getD []

def step (a : Rows T) (d : Direction T) :=
  j.store a d.dst (d :: row j a d.dst)

def gather (ds : List (Direction T)) : Rows T :=
  ds.foldl (step j) (j.empty _)

variable [DecidableEq N]

theorem row_eq (ds : List (Direction T)) (x : N) :
    row j (gather j ds) x = ds.reverse.filter (fun d => decide (d.dst = x)) := by
  have aux (l : List (Direction T)) (a : Rows T) (size : a.size = j.size) :
      row j (l.foldl (step j) a) x =
      (l.reverse.filter (fun d => decide (d.dst = x))) ++ row j a x := by
    induction l generalizing a with
    | nil => simp
    | cons d l ih =>
      rw [List.foldl_cons,ih _ (by rw [step,Addresses.size_store,size]),
        List.reverse_cons,List.filter_append,List.append_assoc]
      by_cases eq : d.dst = x
      · subst x
        simp [row,step,j.same size]
      · simp [row,step,j.other eq,eq]
  rw [gather,aux ds (j.empty _) Array.size_replicate]
  simp [row,j.empty_get]

variable {ds : List (Direction T)}

def children (a : Rows T) (d : Direction T) :=
  (row j a d.src).filter fun c => decide (c.src ≠ d.dst)

def traversal (ds : List (Direction T)) (nd : ds.Nodup) (full : ∀ d, d ∈ ds) :
    Traversal T :=
  let a := gather j ds
  { children := children j a
    exact_children := by
      intro d c
      simp [a,children,row_eq,full,Direction.Child,and_comm]
    distinct := by
      intro d
      rw [children,show a = gather j ds from rfl,row_eq]
      exact ((List.nodup_reverse.mpr nd).filter _).filter _ }

theorem row_le (d : Direction T) (nd : ds.Nodup) :
    (row j (gather j ds) d.src).length ≤ (children j (gather j ds) d).length + 1 := by
  have nodup : (row j (gather j ds) d.src).Nodup := by
    rw [row_eq]
    exact (List.nodup_reverse.mpr nd).filter _
  suffices sub : row j (gather j ds) d.src ⊆ d.flip :: children j (gather j ds) d from
    nodup.length_le_of_subset sub
  intro c hc
  by_cases eq : c.src = d.dst
  · have dst : c.dst = d.src := by
      rw [row_eq] at hc
      exact of_decide_eq_true (List.mem_filter.mp hc).2
    apply List.mem_cons.mpr
    left
    cases c
    cases d
    simp only [Direction.flip,Direction.mk.injEq]
    exact ⟨eq,dst⟩
  · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hc,decide_eq_true eq⟩))

end Stars

namespace Cuts

theorem Basic.bound {i : Wire D} (h : Basic D i) (t : Traversal D.tree) :
    (t.children i.1).length ≤ 3 := by
  have aux (p : PairIn D i.1) : (t.children i.1).length ≤ 2 := by
    suffices sub : t.children i.1 ⊆ [p.x.1,p.y.1] from
      (t.distinct _).length_le_of_subset sub
    intro x hx
    simpa using p.all x ((t.exact_children _ _).mp hx)
  cases h with
  | leaf k =>
    have nil : t.children i.1 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨eq,ne⟩ := (t.exact_children _ _).mp hx
      exact ne (D.leaf (D.real _ k) _ _ (by rw [D.inverse,← eq]; exact D.tree.symm x.edge)
        (by rw [D.inverse]; exact i.1.edge))
    simp [nil]
  | series p _ _ | pair p _ _ _ => exact Nat.le_succ_of_le (aux p)
  | triple p _ _ _ _ =>
    suffices sub : t.children i.1 ⊆ [p.x.1,p.y.1,p.z.1] from
      (t.distinct _).length_le_of_subset sub
    intro x hx
    simpa using p.all x ((t.exact_children _ _).mp hx)

theorem Basic.row_bound [DecidableEq N] {ds : List (Direction D.tree)}
    {i : Wire D} (h : Basic D i) (j : Addresses N) (nd : ds.Nodup) (full : ∀ d, d ∈ ds) :
    (Stars.row j (Stars.gather j ds) i.1.src).length ≤ 4 :=
  Nat.le_trans (Stars.row_le j _ nd) (Nat.succ_le_succ (h.bound (Stars.traversal j ds nd full)))

end Cuts
end ConvexOrthogonal.SPQR
