import ConvexOrthogonal.GeneralBiconnected.ChoiceList
import ConvexOrthogonal.SeriesParallel.ClosureScan

/-! §5.5. Enumerate the sets C depth first. One accumulator carries
both the winning value and its payload. The algorithm never builds
the list of combinations used in the specification. -/
namespace ConvexOrthogonal.MessageBounds
open Table Plane.Removal
variable {E X : Type} [DecidableEq E]

abbrev Winner (X : Type) := Option (Nat × X)

def chooseBest : Winner X → Winner X → Winner X
  | none, y => y
  | x, none => x
  | some x, some y => if y.1 < x.1 then some y else some x

def price (x : Winner X) : Cost := x.map Prod.fst

theorem choose_iff (x y : Winner X) (b : Nat) :
    Below (price (chooseBest x y)) b ↔ Below (price x) b ∨ Below (price y) b := by
  have some_iff (z : ℕ × X) : Below (price (some z)) b ↔ z.1 ≤ b := by
    change Below (some z.1) b ↔ _
    exact ⟨fun ⟨k,e,h⟩ => (Option.some.inj e).symm ▸ h,fun h => ⟨_,rfl,h⟩⟩
  have none_iff : ¬ Below (price (none : Winner X)) b := by simp [price,Below]
  cases x with
  | none => rw [chooseBest,or_iff_right none_iff]
  | some a =>
    cases y with
    | none => rw [chooseBest,or_iff_left none_iff]; simp
    | some c =>
      rw [chooseBest]
      split <;> simp only [some_iff] <;> omega

theorem choose_mem (x y : Winner X) : chooseBest x y = x ∨ chooseBest x y = y := by
  cases x <;> cases y <;> simp [chooseBest]
  omega

def stream : Nat → List E → (Finset E → Winner X) → Winner X → Winner X
  | 0,_,f,z => chooseBest z (f ∅)
  | _+1,[],f,z => chooseBest z (f ∅)
  | k+1,x :: xs,f,z => stream (k+1) xs f (stream k xs (fun c => f (insert x c)) z)

theorem stream_iff (k : Nat) (xs : List E) (f : Finset E → Winner X) (z : Winner X) (b) :
    Below (price (stream k xs f z)) b ↔
      Below (price z) b ∨ ∃ c ∈ upTo k xs, Below (price (f c)) b := by
  induction xs generalizing f z k with
  | nil => cases k <;> simp [stream,choose_iff,upTo]
  | cons x xs ih =>
    cases k with
    | zero => simp [stream,choose_iff,upTo]
    | succ k =>
      rw [stream,ih,ih,upTo]
      simp only [List.mem_append,List.mem_map]
      grind

theorem stream_mem (k : Nat) (xs : List E) (f : Finset E → Winner X) (z : Winner X) :
    stream k xs f z = z ∨ ∃ c ∈ upTo k xs, stream k xs f z = f c := by
  induction xs generalizing f z k with
  | nil => cases k <;> simpa [stream,upTo] using choose_mem z (f ∅)
  | cons x xs ih =>
    cases k with
    | zero => simpa [stream,upTo] using choose_mem z (f ∅)
    | succ k =>
      rw [stream,upTo]
      rcases ih (k+1) f (stream k xs (fun c => f (insert x c)) z) with eq|⟨c,hc,e⟩
      · rw [eq]
        rcases ih k (fun c => f (insert x c)) z with hz|⟨c,hc,e⟩
        · exact .inl hz
        exact .inr ⟨_,List.mem_append_left _ (List.mem_map_of_mem hc),e⟩
      · exact .inr ⟨c,List.mem_append_right _ hc,e⟩

theorem stream_price (k : Nat) (xs : List E) (f : Finset E → Winner X) :
    price (stream k xs f none) = best (upTo k xs) (fun c => price (f c)) := by
  apply Table.ext
  intro b
  rw [stream_iff,best_iff]
  simp [price,Below]

def visits : Nat → List E → Nat
  | 0,_ => 1
  | _+1,[] => 1
  | k+1,_ :: xs => 1 + visits k xs + visits (k+1) xs

def stack : Nat → List E → Nat
  | 0,_ => 1
  | _+1,[] => 1
  | k+1,_ :: xs => 1 + max (stack k xs) (stack (k+1) xs)

theorem visits_eq (k : Nat) (xs : List E) :
    visits k xs + 1 = 2 * (upTo k xs).length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [visits,upTo,List.length_append,List.length_map]
      have := ih k
      have := ih (k+1)
      omega

omit [DecidableEq E] in
theorem stack_le (k : Nat) (xs : List E) : stack k xs ≤ xs.length + 1 := by
  induction xs generalizing k with
  | nil => cases k <;> simp [stack]
  | cons x xs ih =>
    cases k with
    | zero => simp [stack]
    | succ k =>
      rw [stack,List.length_cons]
      have := ih k
      have := ih (k+1)
      omega

end ConvexOrthogonal.MessageBounds
