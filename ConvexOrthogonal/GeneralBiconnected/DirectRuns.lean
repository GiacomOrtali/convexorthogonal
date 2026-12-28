import ConvexOrthogonal.GeneralBiconnected.DirectMenu
import ConvexOrthogonal.GeneralBiconnected.DirectCountJobs

/-! §5.4. Sum the actual running times of the independent queries.
Each occurrence is charged, including repeated identical requests. -/
namespace ConvexOrthogonal.SPQR.Mixed.Independent
open Finset
variable {A : Type}

def Visits (xs : List A) (job : A → ℕ → Prop) (time : ℕ) :=
  ∃ t : A → ℕ, (∀ a ∈ xs, job a (t a)) ∧ (xs.map t).sum = time

theorem visits {xs : List A} {job : A → ℕ → Prop} {count : A → ℕ} {u : ℕ}
    (h : ∀ a ∈ xs, ∃ t, job a t ∧ t ≤ count a * u) :
    ∃ t, Visits xs job t ∧ t ≤ (xs.map count).sum * u := by
  classical
  choose! t ok le using h
  refine ⟨_,⟨t,ok,rfl⟩,?_⟩
  clear ok
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (le _ List.mem_cons_self) (ih (fun _ m => le _ (List.mem_cons_of_mem _ m)))

def Group (xs : Finset A) (job : A → ℕ → Prop) (time : ℕ) :=
  ∃ t : A → ℕ, (∀ a ∈ xs, job a (t a)) ∧ ∑ a ∈ xs, t a = time

theorem group {xs : Finset A} {job : A → ℕ → Prop} {count : A → ℕ} {u : ℕ}
    (h : ∀ a ∈ xs, ∃ t, job a t ∧ t ≤ count a * u) :
    ∃ t, Group xs job t ∧ t ≤ (∑ a ∈ xs, count a) * u := by
  classical
  choose! t ok le using h
  refine ⟨_,⟨t,ok,rfl⟩,?_⟩
  rw [sum_mul]
  exact sum_le_sum le

end ConvexOrthogonal.SPQR.Mixed.Independent
