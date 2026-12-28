import ConvexOrthogonal.SeriesParallel.Schedule

/-! §4.5 le:all-tables. Eagerly store the result of each local
computation in an array indexed by the directed tree edges.
No recomputation of earlier messages at a lookup. -/
namespace ConvexOrthogonal.SPQR.Direction
variable {N M : Type} {T : Tree N}

/-- The slot numbers are supplied by the incidence representation.
The size bound does not require the numbering to preserve DFS order. -/
structure Slots (T : Tree N) where
  size : Nat
  index : Direction T → Nat
  bound : ∀ i, index i < size
  distinct : Function.Injective index

namespace Slots
variable (s : Slots T) (f : Rule T M) (initial : Direction T → M)

/-- Existence for any complete list. Looking up an index by linear search
is not part of the array algorithm. -/
theorem exists_numbering [DecidableEq (Direction T)] (ds : List (Direction T))
    (all : ∀ d, d ∈ ds) : ∃ t : Slots T, t.size = ds.length := by
  have b (d) := List.idxOf_lt_length_iff.mpr (all d)
  have inj : Function.Injective (fun d => ds.idxOf d) := by
    intro x y he
    have e := congrArg (fun i : Nat => ds[i]?) he
    simpa only [List.getElem?_eq_getElem (b x),List.getElem?_eq_getElem (b y),
      List.getElem_idxOf (b x),List.getElem_idxOf (b y),Option.some.injEq] using e
  exact ⟨⟨ds.length,fun d => ds.idxOf d,b,inj⟩,rfl⟩

def get (a : Array (Option M)) (d : Direction T) : M :=
  (a[s.index d]?).join.getD (initial d)

def put (a : Array (Option M)) (d : Direction T) :=
  let v := f d fun c _ => s.get initial a c
  a.setIfInBounds (s.index d) (some v)

def execute (ds : List (Direction T)) : Array (Option M) :=
  ds.foldl (s.put f initial) (Array.replicate s.size none)

theorem allocated (ds : List (Direction T)) : (s.execute f initial ds).size = s.size := by
  have aux (xs : List (Direction T)) (a : Array (Option M)) :
      (xs.foldl (s.put f initial) a).size = a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons d xs ih => rw [List.foldl_cons,ih,put,Array.size_setIfInBounds]
  rw [execute,aux,Array.size_replicate]

variable [DecidableEq (Direction T)]

theorem get_put {a : Array (Option M)} (ha : a.size = s.size) (d : Direction T) :
    s.get initial (s.put f initial a d) = write f (s.get initial a) d := by
  funext i
  rw [write]
  by_cases eq : i = d
  · subst i
    simp [put,get,ha,s.bound]
  · have ne : s.index d ≠ s.index i := fun h => eq (s.distinct h).symm
    simp [put,get,ne,eq]

theorem execute_eq (ds : List (Direction T)) :
    s.get initial (s.execute f initial ds) = ds.foldl (write f) initial := by
  have aux (xs : List (Direction T)) (a : Array (Option M)) (h : a.size = s.size) :
      s.get initial (xs.foldl (s.put f initial) a) = xs.foldl (write f) (s.get initial a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons d xs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih _ (by rw [put,Array.size_setIfInBounds,h]),
        s.get_put f initial h]
  have init : s.get initial (Array.replicate s.size none) = initial := by
    funext d
    simp [get,s.bound]
  rw [execute,aux _ _ Array.size_replicate,init]

end Slots
end ConvexOrthogonal.SPQR.Direction
