import ConvexOrthogonal.Preliminaries.FanData

/-! §2 de:5. Mark the beginning of the cyclic order at rank zero.
Every new edge splits the original cycle into nonempty intervals,
each with at least two old skeleton edges. -/
namespace ConvexOrthogonal.SPQR.Cycles
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {i : N}
    {k l : Fin (C.fan.extra i + 1)} (p : k.val+1 = l.val)

def interval (i : N) (P : Nat → Prop) (e : E) :=
  ∃ j, D.tree.adj j i ∧ P (C.rank i j) ∧ D.expansion j i e

theorem branch (hi : D.kind i = .S) (e : E) : ∃ j, D.tree.adj j i ∧ D.expansion j i e := by
  refine (Tree.branches (T:=D.tree) (a:=i) (D.q e)).resolve_left ?_
  intro eq
  have g : D.kind i = .Q := eq ▸ D.q_kind e
  rw [hi] at g
  contradiction

include p in
theorem split_sizes :
    2 ≤ k.val + 2 ∧ k.val + 2 + 2 ≤ C.extra i + 3 := by
  have : l.val < C.extra i + 1 := l.isLt
  omega

variable [DecidableEq N]
include p

theorem initial_interval (e : E) :
    C.refineData.expansion ⟨i,k⟩ ⟨i,l⟩ e ↔ C.interval i (fun r => r < k.val+2) e := by
  change (C.fan.tree D.tree).side ⟨i,k⟩ ⟨i,l⟩ (C.fan.first (D.q e)) ↔ _
  rw [Fan.prefix_iff p]
  have lt : l.val < C.extra i + 1 := l.isLt
  constructor
  · intro h
    obtain ⟨j,hj,g⟩ := branch (C.nonsingle p) e
    rw [Fan.there (x:=C.fan.first (D.q e)) hj g] at h
    change min (C.rank i j - 1) (C.extra i) ≤ k.val at h
    exact ⟨j,hj,by omega,g⟩
  · rintro ⟨j,hj,a,g⟩
    rw [Fan.there (x:=C.fan.first (D.q e)) hj g]
    change min (C.rank i j - 1) (C.extra i) ≤ k.val
    omega

theorem final_interval (e : E) :
    C.refineData.expansion ⟨i,l⟩ ⟨i,k⟩ e ↔ C.interval i (fun r => k.val+2 ≤ r) e := by
  change (C.fan.tree D.tree).side ⟨i,l⟩ ⟨i,k⟩ (C.fan.first (D.q e)) ↔ _
  rw [Fan.suffix_iff p]
  have lt : l.val < C.extra i + 1 := l.isLt
  constructor
  · intro h
    obtain ⟨j,hj,g⟩ := branch (C.nonsingle p) e
    rw [Fan.there (x:=C.fan.first (D.q e)) hj g] at h
    change k.val < min (C.rank i j - 1) (C.extra i) at h
    exact ⟨j,hj,by omega,g⟩
  · rintro ⟨j,hj,a,g⟩
    rw [Fan.there (x:=C.fan.first (D.q e)) hj g]
    change k.val < min (C.rank i j - 1) (C.extra i)
    omega

theorem new_poles :
    C.refineData.poles ⟨i,k⟩ ⟨i,l⟩ = (C.vertex i 0,C.vertex i (k.val+2)) ∧
    C.refineData.poles ⟨i,l⟩ ⟨i,k⟩ = (C.vertex i 0,C.vertex i (k.val+2)) := by
  have le : k.val ≤ l.val := by omega
  simp [Data.poles,refineData,C.nonsingle p,Nat.min_eq_left le,Nat.min_eq_right le]

end ConvexOrthogonal.SPQR.Cycles
