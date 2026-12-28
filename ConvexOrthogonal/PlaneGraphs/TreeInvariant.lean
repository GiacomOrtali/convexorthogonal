import ConvexOrthogonal.PlaneGraphs.TreeStack

/-!
# §§3.4 and 6. The discovery invariant

Every neighbor of a discovered vertex is either discovered or on
the stack. A pending pair records its source, so a first visit can
store a strictly earlier parent. The root is the only exception.
-/
namespace ConvexOrthogonal.Flow.Network.TreeScan
open Finset
variable {V A : Type} {n : ℕ} (ix : V ↪ Fin n) (a : Rows V n)

def marked (s : State V n) (x : V) := ∃ u h, get ix s x = some (u,h)
def ready (s : State V n) (x : V) := marked ix s x ∨ ∃ u, (u,x) ∈ s.todo

structure Valid (r : V) (s : State V n) : Prop where
  stamp : ∀ x u t, get ix s x = some (u,t) → t < s.fee ∧
    (x ≠ r → x ∈ row ix a u ∧ ∃ v h, get ix s u = some (v,h) ∧ h < t)
  pending : ∀ u x, (u,x) ∈ s.todo → x ≠ r → marked ix s u ∧ x ∈ row ix a u
  seed : ready ix s r
  closed : ∀ x, marked ix s x → ∀ y ∈ row ix a x, ready ix s y

theorem begin_valid (r : V) : Valid ix a r (start r) := by
  refine ⟨?_,?_,.inr ⟨r,List.mem_cons_self⟩,?_⟩
  · intro x u t h
    simp at h
  · intro u x h ne
    simp [start,ne] at h
  · rintro x ⟨u,t,h⟩
    simp at h

variable {ix a} {r : V} {s : State V n}

theorem Valid.step (h : Valid ix a r s) : Valid ix a r (tick ix a s) := by
  rw [tick]
  cases e : s.todo with
  | nil => exact h
  | cons p ps =>
    rcases p with ⟨u,x⟩
    have old {y v} (m : (v,y) ∈ ps) (ne : y ≠ r) :=
      h.pending v y (by rw [e]; exact List.mem_cons_of_mem _ m) ne
    simp only
    cases z : get ix s x with
    | some info =>
      have keep {y} (p : ready ix s y) : ready ix (skip s ps) y := by
        rcases p with seen | ⟨v,m⟩
        · exact .inl seen
        rw [e,List.mem_cons] at m
        rcases m with same | m
        · have eq := congrArg Prod.snd same
          change y = x at eq
          subst y
          exact .inl ⟨info.1,info.2,z⟩
        exact .inr ⟨_,m⟩
      refine ⟨?_,fun _ _ m ne => old m ne,keep h.seed,
        fun y markedY v mem => keep (h.closed _ markedY _ mem)⟩
      intro y v t stamped
      obtain ⟨lt,p⟩ := h.stamp y v t stamped
      exact ⟨lt.trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)),p⟩
    | none =>
      let s' := visit ix a s u x ps
      have newX : marked ix s' x := ⟨u,s.fee,wrote ..⟩
      have keep_get {y v t} (old : get ix s y = some (v,t)) :
          get ix s' y = some (v,t) := by
        have ne : x ≠ y := by rintro rfl; rw [z] at old; contradiction
        exact (untouched ix a s u ne ps).trans old
      have keep_mark {y} (m : marked ix s y) : marked ix s' y := by
        obtain ⟨v,t,o⟩ := m
        exact ⟨v,t,keep_get o⟩
      have keep {y} (p : ready ix s y) : ready ix s' y := by
        rcases p with seen | ⟨v,m⟩
        · exact .inl (keep_mark seen)
        rw [e,List.mem_cons] at m
        rcases m with same | m
        · have eq := congrArg Prod.snd same
          change y = x at eq
          exact .inl (eq.symm ▸ newX)
        exact .inr ⟨_,List.mem_append_right _ m⟩
      change Valid ix a r s'
      refine ⟨?_,?_,keep h.seed,?_⟩
      · intro y v t st
        have more : s.fee < s'.fee := by simp [s',visit]; omega
        by_cases eq : x = y
        · subst y
          unfold s' at st
          rw [wrote] at st
          cases st
          refine ⟨more,?_⟩
          intro ne
          obtain ⟨⟨w,j,seen⟩,m⟩ := h.pending u x (by rw [e]; exact List.mem_cons_self) ne
          exact ⟨m,w,j,keep_get seen,(h.stamp _ _ _ seen).1⟩
        unfold s' at st
        rw [untouched ix a _ _ eq] at st
        obtain ⟨lt,p⟩ := h.stamp _ _ _ st
        refine ⟨lt.trans more,fun ne => ?_⟩
        obtain ⟨m,w,j,o,before⟩ := p ne
        exact ⟨m,w,j,keep_get o,before⟩
      · intro v y m ne
        rcases List.mem_append.mp m with fresh | rest
        · obtain ⟨w,hw,eq⟩ := List.mem_map.mp fresh
          cases eq
          exact ⟨newX,hw⟩
        exact ⟨keep_mark (old rest ne).1,(old rest ne).2⟩
      · rintro y ⟨v,t,st⟩ w mem
        by_cases eq : x = y
        · subst y
          exact .inr ⟨x,List.mem_append_left _ (List.mem_map_of_mem mem)⟩
        unfold s' at st
        rw [untouched ix a _ _ eq] at st
        exact keep (h.closed y ⟨v,t,st⟩ w mem)

theorem Valid.after (h : Valid ix a r s) (k : ℕ) : Valid ix a r (walk ix a k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih h.step

end ConvexOrthogonal.Flow.Network.TreeScan
