import ConvexOrthogonal.SeriesParallel.ClosureScan
import ConvexOrthogonal.SeriesParallel.StateCount

/-! §§4.2–4.4. Combining tables of independently optimized children.
The two inputs may be infinite families of drawings. A single drawing
can realize more than one state. No existence of minimizers is assumed. -/
namespace ConvexOrthogonal
namespace Table
open Plane.Removal
variable {A B X Y S : Type}

def join (xs : List X) (ys : List Y) (test : X → Y → Bool)
    (C : X → Cost) (D : Y → Cost) : Cost :=
  best xs fun x => best ys fun y => if test x y then sumCost (C x) (D y) else none

theorem join_below {xs : List X} {ys : List Y} {test : X → Y → Bool}
    {C : X → Cost} {D : Y → Cost} {b : Nat} :
    Below (join xs ys test C D) b ↔
      ∃ x ∈ xs, ∃ y ∈ ys, test x y = true ∧
        ∃ i j, Below (C x) i ∧ Below (D y) j ∧ i+j ≤ b := by
  simp only [join,best_iff]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    split at h
    · exact ⟨x,hx,y,hy,by assumption,sumCost_below.mp h⟩
    · simp [Below] at h
  · rintro ⟨x,hx,y,hy,ok,h⟩
    exact ⟨x,hx,y,hy,by rw [ite_eq_left ok]; exact sumCost_below.mpr h⟩

theorem exact_below {R : A → X → Prop} {c : A → Nat} {x : X} {b : Nat} :
    Below (exactCost R c x) b ↔ ∃ a, R a x ∧ c a ≤ b := by
  rw [exactCost, minimum_below]
  exact ⟨fun ⟨_,⟨a,h,e⟩,le⟩ => ⟨a,h,e ▸ le⟩, fun ⟨a,h,le⟩ => ⟨_,⟨a,h,rfl⟩,le⟩⟩

def product (R : A → X → Prop) (T : B → Y → Prop)
    (ok : X → Y → S → Prop) (z : A × B) (s : S) :=
  ∃ x y, R z.1 x ∧ T z.2 y ∧ ok x y s

def add (c : A → Nat) (d : B → Nat) (z : A × B) := c z.1 + d z.2

theorem join_exact (R : A → X → Prop) (T : B → Y → Prop)
    (c : A → Nat) (d : B → Nat) {xs : List X} {ys : List Y}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    {ok : X → Y → S → Prop} {s : S} {test : X → Y → Bool}
    (correct : ∀ x y, test x y = true ↔ ok x y s) :
    join xs ys test (exactCost R c) (exactCost T d) =
      exactCost (product R T ok) (add c d) s := by
  apply Table.ext
  intro b
  rw [join_below,exact_below]
  constructor
  · rintro ⟨x,_,y,_,accept,i,j,hi,hj,le⟩
    obtain ⟨a,ha,la⟩ := exact_below.mp hi
    obtain ⟨z,hz,lz⟩ := exact_below.mp hj
    exact ⟨(a,z),⟨x,y,ha,hz,(correct x y).mp accept⟩,Nat.le_trans (Nat.add_le_add la lz) le⟩
  · rintro ⟨⟨a,z⟩,⟨x,y,ha,hz,accept⟩,le⟩
    exact ⟨x,hx x,y,hy y,(correct x y).mpr accept,_,_,
      exact_below.mpr ⟨a,ha,Nat.le_refl _⟩,exact_below.mpr ⟨z,hz,Nat.le_refl _⟩,le⟩

/-- This witness attains the computed value even when an entry is
reached by several pairs of child states. -/
theorem join_witness {R : A → X → Prop} {T : B → Y → Prop}
    {c : A → Nat} {d : B → Nat} {xs : List X} {ys : List Y}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    {ok : X → Y → S → Prop} {s : S} {test : X → Y → Bool}
    (correct : ∀ x y, test x y = true ↔ ok x y s) {n : Nat}
    (val : join xs ys test (exactCost R c) (exactCost T d) = some n) :
    ∃ a z x y, R a x ∧ T z y ∧ ok x y s ∧ c a + d z = n ∧
      ∀ a' z' x' y', R a' x' → T z' y' → ok x' y' s → n ≤ c a' + d z' := by
  rw [join_exact R T c d hx hy correct,exactCost,minimum_some] at val
  obtain ⟨⟨⟨a,z⟩,⟨x,y,ha,hz,hk⟩,eq⟩,lb⟩ := val
  exact ⟨a,z,x,y,ha,hz,hk,eq,fun a' z' x' y' h₁ h₂ h₃ =>
    lb _ ⟨(a',z'),⟨x',y',h₁,h₂,h₃⟩,rfl⟩⟩

end Table

namespace StateCode
variable {D : Type} (u v : PoleSpec D)

/-- Existence of a bounded list, separate from the task of efficiently
enumerating feasible port records. -/
theorem list_exists : ∃ xs : List (State u v), (∀ x, x ∈ xs) ∧ xs.length ≤ bound := by
  classical
  obtain ⟨f,inj⟩ := constant_bound u v
  let decode : Fin bound → Option (State u v) :=
    fun i => if h : ∃ s, f s = i then some h.choose else none
  have inv (s : State u v) : decode (f s) = some s := by
    unfold decode
    split
    next h => exact congrArg some (inj h.choose_spec)
    next h => exact (h ⟨s,rfl⟩).elim
  refine ⟨(List.finRange bound).filterMap decode,fun s => ?_,?_⟩
  · exact List.mem_filterMap.mpr ⟨f s,List.mem_finRange _,inv _⟩
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_finRange)

end StateCode
end ConvexOrthogonal
