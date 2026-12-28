import ConvexOrthogonal.PlaneGraphs.TreeRows

/-!
# §§3.4 and 6. A stack traversal with an explicit visit counter

Discover a vertex only on its first pop. Scan its row then, pushing
one pending pair per incidence. The counter pays for both reading
the row and building the new stack prefix. Rows and parent records
are addressed by the same vertex number.
-/
namespace ConvexOrthogonal.Flow.Network.TreeScan
open Finset
variable {V A : Type} {n : ℕ} (ix : V ↪ Fin n) (a : Rows V n)

structure State (V : Type) (n : ℕ) where
  table : Vector (Option (V × ℕ)) n
  todo : List (V × V)
  fee : ℕ

def get (s : State V n) (x : V) := s.table[ix x]

def start (r : V) : State V n := ⟨Vector.replicate n none,[(r,r)],0⟩

def skip (s : State V n) (ps : List (V × V)) : State V n :=
  ⟨s.table,ps,s.fee + 2⟩

def visit (s : State V n) (u x : V) (ps : List (V × V)) : State V n :=
  let ys := row ix a x
  ⟨s.table.set (ix x) (some (u,s.fee)),ys.map (Prod.mk x) ++ ps,s.fee + 3*ys.length + 4⟩

def tick (s : State V n) : State V n :=
  match s.todo with
  | [] => s
  | (u,x) :: ps => match get ix s x with
    | some _ => skip s ps
    | none => visit ix a s u x ps

def walk : ℕ → State V n → State V n
  | 0, s => s
  | k+1, s => walk k (tick ix a s)

@[simp] theorem initial (r x : V) : get ix (start (n:=n) r) x = none := by simp [get,start]

@[simp] theorem wrote (s : State V n) (u x : V) (ps) :
    get ix (visit ix a s u x ps) x = some (u,s.fee) := by
  simp [get,visit]

theorem untouched (s : State V n) (u : V) {x z : V} (ne : x ≠ z) (ps) :
    get ix (visit ix a s u x ps) z = get ix s z := by
  have diff : (ix x).val ≠ (ix z).val := fun e => ne (ix.injective (Fin.ext e))
  simp [get,visit,diff]

variable [Fintype V]

def reserve (s : State V n) (x : V) :=
  if (get ix s x).isSome then 0 else (row ix a x).length

def left (s : State V n) := ∑ x, reserve ix a s x

def remaining (s : State V n) := s.todo.length + left ix a s
def credit (s : State V n) := s.fee + 4*s.todo.length + 7 * left ix a s

theorem spend (s : State V n) (u x : V) (ps) (free : get ix s x = none) :
    left ix a s = left ix a (visit ix a s u x ps) + (row ix a x).length := by
  classical
  unfold left
  rw [← sum_erase_add _ _ (mem_univ x),
      ← sum_erase_add _ (reserve ix a (visit ix a s u x ps)) (mem_univ x)]
  have sum : ∑ z ∈ univ.erase x, reserve ix a (visit ix a s u x ps) z =
      ∑ z ∈ univ.erase x, reserve ix a s z := by
    refine sum_congr rfl fun z hz => ?_
    rw [reserve,untouched ix a _ _ (mem_erase.mp hz).1.symm]
    rfl
  rw [sum]
  simp only [reserve,free,wrote,Option.isSome_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,Nat.add_zero]

theorem advance (s : State V n) :
    credit ix a (tick ix a s) ≤ credit ix a s ∧
    remaining ix a (tick ix a s) = remaining ix a s - 1 ∨ s.todo = [] := by
  cases h : s.todo with
  | nil => exact .inr rfl
  | cons p ps =>
    left
    rcases p with ⟨u,x⟩
    simp only [tick,h]
    cases g : get ix s x with
    | some y =>
      have e : left ix a (skip s ps) = left ix a s := rfl
      simp only [credit,remaining,e,h,List.length_cons]
      simp only [skip]
      omega
    | none =>
      have e := spend ix a s u x ps g
      simp only [credit,remaining,h,List.length_cons]
      rw [e]
      simp only [visit,List.length_append,List.length_map]
      omega

theorem walk_cost (k : ℕ) (s : State V n) :
    credit ix a (walk ix a k s) ≤ credit ix a s ∧
      (remaining ix a s ≤ k → (walk ix a k s).todo = []) := by
  induction k generalizing s with
  | zero =>
    exact ⟨le_rfl,fun h => List.length_eq_zero_iff.mp
      (by unfold remaining at h; rw [walk]; omega)⟩
  | succ k ih =>
    rw [walk]
    rcases advance ix a s with ⟨m,e⟩ | empty
    · obtain ⟨h,c⟩ := ih (tick ix a s)
      exact ⟨h.trans m,fun _ => c (by omega)⟩
    have fixed : walk ix a k s = s := by
      clear ih
      induction k with
      | zero => rfl
      | succ k h => rw [walk,show tick ix a s = s by rw [tick,empty],h]
    rw [show tick ix a s = s by rw [tick,empty],fixed]
    exact ⟨le_rfl,fun _ => empty⟩

end ConvexOrthogonal.Flow.Network.TreeScan
