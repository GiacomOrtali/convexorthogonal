import ConvexOrthogonal.GeneralBiconnected.RigidPoleCells

/-! §5.3. Split an aggregate pole angle back into the original
ordered sector list. At least one real inside dart and one outside
dart are incident, so every sector is of size one, two or three. -/
namespace ConvexOrthogonal.PortRecord
variable {D : Type} {p : PoleSpec D}

private def symbolize (n : Nat) : Option Letter :=
  if n = 1 then some .T else if n = 2 then none else some .F

def exterior (a : PortRecord p) :=
  (a.sectors.drop (a.block.length - 1)).map symbolize

theorem exterior_length (a : PortRecord p) :
    a.exterior.length = p.outside.length + 1 := by
  have pos := List.length_pos_of_ne_nil p.inside_ne
  rw [exterior,List.length_map,List.length_drop,a.sizes,List.length_append,
    a.block_perm.length_eq,a.rest_perm.length_eq]
  omega

theorem exterior_sum (a : PortRecord p) :
    (a.exterior.map sectorSize).sum = (a.alpha : Int) := by
  have hi := List.length_pos_of_ne_nil p.inside_ne
  have ho := List.length_pos_of_ne_nil p.outside_ne
  have n := a.sizes
  rw [List.length_append,a.block_perm.length_eq,a.rest_perm.length_eq] at n
  have bound : ∀ t ∈ a.sectors, t ≤ 3 := by
    intro t h
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp h
    let ds := l ++ r
    have pr : a.sectors.Perm (t :: ds) := by rw [e]; exact List.perm_middle
    have sz := pr.length_eq
    rw [List.length_cons] at sz
    have ne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨y,ys,eq⟩ := List.exists_cons_of_ne_nil ne
    rw [eq] at pr
    have hy := a.positive y (pr.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
    have sum := pr.sum_eq
    rw [a.total,List.sum_cons,List.sum_cons] at sum
    omega
  suffices ∀ xs : List Nat, xs ⊆ a.sectors →
      ((xs.map symbolize).map sectorSize).sum = (xs.sum : Int) from
    this _ (List.drop_subset _ _)
  intro xs h
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have mt := h List.mem_cons_self
    have lo := a.positive _ mt
    have hi := bound _ mt
    have eq : sectorSize (symbolize t) = (t : Int) := by
      have cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases cases with rfl | rfl | rfl <;> rfl
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,eq,
      ih (fun _ m => h (List.mem_cons_of_mem _ m))]
    omega

end ConvexOrthogonal.PortRecord
