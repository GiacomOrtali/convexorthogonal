import ConvexOrthogonal.GeneralBiconnected.DirectRuns
import ConvexOrthogonal.GeneralBiconnected.DirectQueryTime

/-! §5.4. Independent query calls in the actual order of the four
nested scans. The price on each accepted branch is the price of
the flow returned for that branch, including its own offsets. -/
namespace ConvexOrthogonal.SPQR.Mixed.Independent
open External Oracle Table Common Direction
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

variable (S : Solver) (K : Rounder) (m : ℕ)
    {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
    {u v : PoleSpec (Dart E)} {q : State u v}

def test (X : Arrangement q) (s : Requests X.layout.child) (t : ℕ) :=
  let x := X.layout.trial q X.messages Choice.solve s
  if X.layout.keys.all (fun k => (X.messages k (s k)).isSome) then
    (X.layout.network q s (fun k => (X.messages k (s k)).getD 0)).DirectAnswer S K m t x
  else t = 0 ∧ x = none

variable [DecidableEq E]

def entries (X : Arrangement q) :=
  let _ := X.eqK
  Visits (X.layout.assignments X.indexed.all) (test S K m X)

def menu (M : Menu q) := Visits M.choices (fun j => entries S K m (M.atChoice j))

variable [DecidableEq J]

def row (P : Scripts J L d u v) (sub : Inputs L d) (q : State u v) (t : ℕ) :=
  if h : q.retain = true then
    menu S K m ((Scripts.rigid P q (q.retain_iff.mp h)).book sub) t
  else t = 0

def rows (P : Scripts J L d u v) (sub : Inputs L d) :=
  Visits ((Enumeration.all u v).filter (Rows.keep true)) (row S K m P sub)

variable {S K m} (hs : VanDenBrand S) (hk : KangPayor K)
include hs hk

theorem solve_entries (X : Arrangement q) (small : X.layout.Compact m) :
    ∃ t, entries S K m X t ∧ t ≤ X.trials * Machine.componentTime S K (1000*m) := by
  let _ := X.eqK
  have work : ∀ s ∈ X.layout.assignments X.indexed.all,
      ∃ t, test S K m X s t ∧ t ≤ (1 : ℕ) * Machine.componentTime S K (1000*m) := by
    intro s mem
    have fit := (Layout.mem_assignments X.indexed s).mp mem
    by_cases h : X.layout.keys.all (fun k => (X.messages k (s k)).isSome) = true
    · obtain ⟨t,run⟩ := X.indexed.direct X.paid fit
        (fun k => (X.messages k (s k)).getD 0) small hs hk
      refine ⟨t,?_,by rw [one_mul]; exact run.time hs hk⟩
      simp only [test,Layout.trial,ite_eq_left h]
      rw [Layout.minimizes X.indexed X.paid s _ fit]
      exact run
    exact ⟨0,by simp [test,Layout.trial,h],Nat.zero_le _⟩
  simpa [entries,Arrangement.trials] using
    (visits (count:=fun _ => 1) (u:=Machine.componentTime S K (1000*m)) work)

theorem solve_menu (M : Menu q) (small : ∀ j ∈ M.choices, (M.atChoice j).layout.Compact m) :
    ∃ t, menu S K m M t ∧ t ≤ M.trials * Machine.componentTime S K (1000*m) :=
  visits (count:=fun j => (M.atChoice j).trials)
    (fun j hj => solve_entries hs hk _ (small j hj))

theorem solve_rows (P : Scripts J L d u v) (sub : Inputs L d) (small : Scripts.Compact P m) :
    ∃ t, rows S K m P sub t ∧ t ≤ Scripts.trials P sub * Machine.componentTime S K (1000*m) := by
  apply visits (count:=Scripts.calls P sub)
  intro q _
  by_cases h : q.retain = true
  · simp only [row,Scripts.calls,dite_eq_left h]
    exact solve_menu hs hk _ (small sub q _)
  exact ⟨0,by simp [row,h],Nat.zero_le _⟩

end ConvexOrthogonal.SPQR.Mixed.Independent
