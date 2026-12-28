import ConvexOrthogonal.SeriesParallel.ArrayPass
import ConvexOrthogonal.SeriesParallel.Traversal

/-!
§4.5 le:all-tables. Direct indexing from node identifiers and one
incident wire per node. A local scan uses at most four candidates.
The node identifiers and a pointer to an arbitrary incident wire are
assumed to be stored in the normalized tree representation.
-/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N : Type} {T : Tree N} {n : Nat}

structure NodeIndex (T : Tree N) (n : Nat) where
  number : N → Nat
  bound : ∀ a, number a < n
  distinct : Function.Injective number
  anchor : N → Direction T
  source : ∀ a, (anchor a).src = a

namespace NodeIndex
variable (b : NodeIndex T n) (t : Traversal T)

def options (a : N) : List (Direction T) :=
  let d := b.anchor a
  d :: ((t.children d).map Direction.flip)

theorem present (i : Direction T) : i ∈ b.options t i.src := by
  have hs := b.source i.src
  rw [options,List.mem_cons]
  by_cases eq : i.dst = (b.anchor i.src).dst
  · have ext (a c : Direction T) (s : a.src = c.src) (d : a.dst = c.dst) : a = c := by
      cases a
      cases c
      simp only [Direction.mk.injEq]
      exact ⟨s,d⟩
    exact .inl (ext _ _ hs.symm eq)
  · exact .inr (List.mem_map.mpr ⟨i.flip,(t.exact_children _ _).mpr ⟨hs.symm,eq⟩,rfl⟩)

variable (degree : ∀ d, (t.children d).length ≤ 3)

include degree in
theorem options_bound (a : N) : (b.options t a).length ≤ 4 := by
  rw [options,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (degree _)

variable [DecidableEq (Direction T)]

def position (i : Direction T) := (b.options t i.src).idxOf i

theorem position_lt (i : Direction T) : b.position t i < (b.options t i.src).length :=
  List.idxOf_lt_length_iff.mpr (b.present t i)

include degree in
theorem local_cost (i : Direction T) :
    b.position t i + 1 ≤ 4 ∧ (b.options t i.src).length ≤ 4 :=
  ⟨Nat.le_trans (b.position_lt t i) (b.options_bound t degree _),b.options_bound t degree _⟩

private theorem eq_of_position {i j : Direction T} (hs : i.src = j.src)
    (e : b.position t i = b.position t j) : i = j := by
  have p := b.position_lt t i
  have q := b.position_lt t j
  unfold position at e p q
  rw [hs] at p e
  have a := congrArg (fun k : Nat => (b.options t j.src)[k]?) e
  simpa only [List.getElem?_eq_getElem p,List.getElem?_eq_getElem q,
    List.getElem_idxOf p,List.getElem_idxOf q,Option.some.injEq] using a

def slots (h : ∀ d, (t.children d).length ≤ 3) : Slots T where
  size := 4*n
  index i := 4*b.number i.src + b.position t i
  bound i := by
    have := b.bound i.src
    have := (b.local_cost t h i).1
    omega
  distinct := by
    intro i j e
    change 4*b.number i.src + b.position t i = 4*b.number j.src + b.position t j at e
    have := (b.local_cost t h i).1
    have := (b.local_cost t h j).1
    exact b.eq_of_position t (b.distinct (by omega)) (by omega)

end NodeIndex
end ConvexOrthogonal.SPQR
