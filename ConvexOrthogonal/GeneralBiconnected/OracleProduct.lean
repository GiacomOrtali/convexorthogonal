import ConvexOrthogonal.GeneralBiconnected.OracleBudget
import ConvexOrthogonal.GeneralBiconnected.Rows

/-! §5.3, sec:oracle-children. Enumerating states with compatible
ports, on a list of frozen keys. Each key can have its own pole
specifications, and a key with no states gives the empty product list
when it occurs. -/
namespace ConvexOrthogonal.Oracle
variable {K E : Type} [DecidableEq K]

namespace Product
variable {X : K → Type}

/-- An assignment whose values are needed only at listed keys. -/
abbrev On (X : K → Type) (ks : List K) := ∀ k, k ∈ ks → X k

def extend (k : K) (ks : List K) (x : X k) (t : On X ks) : On X (k :: ks) :=
  fun i hi => if e : i = k then e.symm ▸ x else t i ((List.mem_cons.mp hi).resolve_left e)

def enumerate (xs : ∀ k, List (X k)) : (ks : List K) → List (On X ks)
  | [] => [fun _ h => False.elim (List.not_mem_nil h)]
  | k :: ks => (xs k).flatMap (fun x => (enumerate xs ks).map (extend k ks x))

variable {ks : List K} {xs : ∀ k, List (X k)} {s : On X ks}

theorem mem_iff : s ∈ enumerate xs ks ↔ ∀ k (h : k ∈ ks), s k h ∈ xs k := by
  induction ks with
  | nil =>
    have e : s = fun _ h => False.elim (List.not_mem_nil h) := by
      funext i m; contradiction
    simp [enumerate,e]
  | cons k ks ih =>
    rw [enumerate,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,ht⟩ i hi
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ht
      unfold extend
      split
      · rename_i e; subst i; exact hx
      · exact (ih.mp mt) _ _
    · intro ok
      let t : On X ks := fun i hi => s i (List.mem_cons_of_mem k hi)
      refine ⟨_,ok k List.mem_cons_self,List.mem_map.mpr ⟨t,ih.mpr (fun i _ => ok i _),?_⟩⟩
      funext i hi
      unfold extend
      split
      · rename_i e; subst i; rfl
      · rfl

theorem size {b : Nat} (h : ∀ k, (xs k).length ≤ b) (ks : List K) :
    (enumerate xs ks).length ≤ b ^ ks.length := by
  induction ks with
  | nil => simp [enumerate]
  | cons k ks ih =>
    have aux (ys : List (X k)) :
        (ys.flatMap (fun x => (enumerate xs ks).map (extend k ks x))).length =
          (enumerate xs ks).length * ys.length := by
      induction ys with
      | nil => simp
      | cons x ys i =>
        rw [List.flatMap_cons,List.length_append,List.length_map,i,List.length_cons,Nat.mul_succ,
          Nat.add_comm]
    rw [enumerate,aux,List.length_cons,Nat.pow_succ]
    exact Nat.mul_le_mul ih (h k)

def all (xs : ∀ k, List (X k)) (ks : List K) (h : ∀ k, k ∈ ks) : List (∀ k, X k) :=
  (enumerate xs ks).map fun t k => t k (h k)

theorem mem_all_iff {t : ∀ k, X k} (h : ∀ k, k ∈ ks) :
    t ∈ all xs ks h ↔ ∀ k, t k ∈ xs k := by
  rw [all,List.mem_map]
  constructor
  · rintro ⟨s,m,rfl⟩ k; exact (mem_iff.mp m) k (h k)
  · intro hm; exact ⟨fun k _ => t k,mem_iff.mpr (fun k _ => hm k),rfl⟩

end Product

variable [DecidableEq E]

def Child.options (c : Child E) : List c.Request :=
  (Enumeration.all c.u c.v).filter fun s => decide
    (s.portU = c.portU ∧ s.portV = c.portV ∧ s.kind = c.role) && s.retain

theorem Child.mem_options {c : Child E} {s : c.Request} : s ∈ c.options ↔ c.Fits s := by
  simp only [options,List.mem_filter,Enumeration.mem_all,true_and,Bool.and_eq_true,
    decide_eq_true_eq,State.retain_iff,Fits,and_assoc]

theorem Child.options_size (c : Child E) : c.options.length ≤ StateCode.bound :=
  Nat.le_trans (List.length_filter_le _ _) (Enumeration.length_bound _ _)

namespace Layout
variable {D : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E} {q : State u v}

def assignments (A : Layout D K E) (all : ∀ k, k ∈ A.keys) : List (Requests A.child) :=
  Product.all (fun k => (A.child k).options) A.keys all

theorem mem_assignments (h : A.Indexed q) (s : Requests A.child) :
    s ∈ A.assignments h.all ↔ Fits A.child s := by
  rw [assignments,Product.mem_all_iff]
  exact forall_congr' (fun _ => Child.mem_options)

theorem assignments_size (h : A.Indexed q) :
    (A.assignments h.all).length ≤ StateCode.bound ^ A.keys.length := by
  rw [assignments,Product.all,List.length_map]
  exact Product.size (fun k => (A.child k).options_size) _

end Layout
end ConvexOrthogonal.Oracle
