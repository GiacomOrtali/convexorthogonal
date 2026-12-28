import ConvexOrthogonal.PlaneGraphs.Spanning

/-!
# §§3.4 and 6. Build adjacency lists for the artificial tree

Store rows in a vector addressed by vertex number. Each arc of the
input list inserts one incidence at each end. Parallel arcs and loops
are retained, so the exact number of entries is twice the list length.
-/
namespace ConvexOrthogonal.Flow.Network.TreeScan
open Finset
variable {V A : Type} {n : ℕ} (ix : V ↪ Fin n)

abbrev Rows (V : Type) (n : ℕ) := Vector (List V) n

def row (a : Rows V n) (x : V) := a[ix x]

def add (a : Rows V n) (x y : V) := a.set (ix x) (y :: row ix a x)

def record (a : Rows V n) (p : V × V) := add ix (add ix a p.1 p.2) p.2 p.1

def gather (pairs : List (V × V)) : Rows V n :=
  pairs.foldl (record ix) (Vector.replicate n [])

theorem same (a : Rows V n) (x y : V) : row ix (add ix a x y) x = y :: row ix a x := by
  simp [row,add]

theorem other (a : Rows V n) {x z : V} (h : x ≠ z) (y : V) :
    row ix (add ix a x y) z = row ix a z := by
  have ne : (ix x).val ≠ (ix z).val := fun e => h (ix.injective (Fin.ext e))
  simp [row,add,ne]

theorem step (a : Rows V n) (x y u v : V) :
    v ∈ row ix (add ix a x y) u ↔ x = u ∧ y = v ∨ v ∈ row ix a u := by
  by_cases e : x = u
  · subst u
    rw [same,List.mem_cons]
    simp [eq_comm]
  rw [other ix _ e]
  simp [e]

theorem mem (pairs : List (V × V)) (x y : V) :
    y ∈ row ix (gather ix pairs) x ↔ (x,y) ∈ pairs ∨ (y,x) ∈ pairs := by
  induction pairs using List.reverseRecOn with
  | nil => simp [gather,row]
  | append_singleton ps z ih =>
    have e : gather ix (ps ++ [z]) = record ix (gather ix ps) z := by simp [gather]
    rw [e,record,step,step,ih]
    rcases z with ⟨u,v⟩
    simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq]
    grind

variable [Fintype V]

def count (a : Rows V n) := ∑ x, (row ix a x).length

theorem increment (a : Rows V n) (x y : V) :
    count ix (add ix a x y) = count ix a + 1 := by
  classical
  unfold count
  rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ (fun z => (row ix a z).length) (mem_univ x)]
  rw [same,List.length_cons,← Nat.add_assoc]
  congr 1
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [other ix _ (mem_erase.mp hz).1.symm]

theorem entries (pairs : List (V × V)) : count ix (gather ix pairs) = 2 * pairs.length := by
  induction pairs using List.reverseRecOn with
  | nil => simp [gather,count,row]
  | append_singleton ps z ih =>
    have e : gather ix (ps ++ [z]) = record ix (gather ix ps) z := by simp [gather]
    rw [e,record,increment,increment,ih,List.length_append]
    simp
    omega

end ConvexOrthogonal.Flow.Network.TreeScan
