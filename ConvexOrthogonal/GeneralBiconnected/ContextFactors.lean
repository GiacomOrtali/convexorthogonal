import ConvexOrthogonal.GeneralBiconnected.ContextPieces

/-! §4 le:21(b). Recover the order of disjoint cyclic factors.
Once a block has been read the first unconsumed dart must start its
own block. This holds also when the first block crossed the chosen
start of the ambient row. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E K : Type} {a b t : List (Dart E)}

theorem start_of_factor (m : CyclicFactor t a) : ∃ z, a.IsRotated (t ++ z) := by
  obtain ⟨p,q,rfl,l,r,e⟩ := m
  refine ⟨r ++ l,List.isRotated_append.trans ?_⟩
  rw [← e,List.append_assoc,← List.append_assoc t r l]
  exact List.isRotated_append

theorem prefix_after {d : Dart E}
    (nd : (a ++ d :: b).Nodup) (used : a ≠ [])
    (hit : d ∈ t) (inside : t ⊆ d :: b) {z}
    (rot : (a ++ d :: b).IsRotated (t ++ z)) : List.IsPrefix t (d :: b) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hit
  have cyc : (d :: b ++ a).IsRotated ((d :: r ++ z) ++ l) := by
    refine List.isRotated_append.trans (rot.trans ?_)
    rw [List.append_assoc]
    exact List.isRotated_append
  have eq := SameCut.same_start (List.perm_append_comm.nodup nd) cyc rfl
  have empty : l = [] := by
    by_contra ne
    have last := List.getLast?_eq_some_getLast used
    have last' := List.getLast?_eq_some_getLast ne
    have both := congrArg List.getLast? eq
    rw [List.getLast?_append,List.getLast?_append,last,last',Option.some_or,Option.some_or] at both
    have same := Option.some.inj both
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_of_mem_getLast? last)
      _ (inside (List.mem_append_left _ (List.mem_of_mem_getLast? last'))) same
  subst l
  rw [List.append_nil] at eq
  rw [List.nil_append] at inside ⊢
  rcases List.append_eq_append_iff.mp eq with ⟨ys,e,_⟩ | ⟨ys,e,_⟩
  · have sub : ys ⊆ d :: b := fun _ h => inside (e.symm ▸ List.mem_append_right _ h)
    have h := (List.nodup_append.mp (rot.perm.nodup nd)).1
    rw [List.nil_append,e] at h
    cases ys with
    | nil => rw [List.append_nil] at e; rw [e]
    | cons j js => exact ((List.nodup_append.mp h).2.2 _ (sub List.mem_cons_self)
        _ List.mem_cons_self rfl).elim
  exact ⟨ys,e.symm⟩

structure Packing (rows : List (List (Dart E))) (labels : List K)
    (f : K → List (Dart E)) : Prop where
  unique : rows.flatten.Nodup
  parts : rows.flatten.Perm (labels.flatMap f)
  all : ∀ i, i ∈ labels
  present : ∀ i, f i ≠ []
  carried : ∀ i, ∃ r ∈ rows, CyclicFactor (f i) r

namespace Packing
variable {rows : List (List (Dart E))} {labels : List K}
  {f : K → List (Dart E)} (p : Packing rows labels f)
include p

theorem owner {d : Dart E} {i j : K} (a : d ∈ f i) (b : d ∈ f j) : i = j := by
  by_contra h
  have pair := (List.nodup_flatMap.mp (p.parts.nodup p.unique)).2
  have dis : List.Disjoint (f i) (f j) := pair.forall (p.all i) (p.all j) h
  exact dis a b

theorem row_unique {a b : List (Dart E)} {d} (ma : a ∈ rows) (mb : b ∈ rows)
    (ha : d ∈ a) (hb : d ∈ b) : a = b := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp ma
  have nd := p.unique
  rw [e,List.flatten_append,List.flatten_cons,List.nodup_append] at nd
  rw [e] at mb
  rcases List.mem_append.mp mb with m | m
  · exact (nd.2.2 d (List.mem_flatten.mpr ⟨_,m,hb⟩) d (List.mem_append_left _ ha) rfl).elim
  rcases List.mem_cons.mp m with rfl | m
  · exact rfl
  exact ((List.nodup_append.mp nd.2.1).2.2 _ ha _ (List.mem_flatten.mpr ⟨_,m,hb⟩) rfl).elim

theorem row_nodup (m : a ∈ rows) : a.Nodup := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp m
  have nd := p.unique
  rw [e,List.flatten_append,List.flatten_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

theorem at_row {i} {d} (m : a ∈ rows) (h : d ∈ a) (e : d ∈ f i) :
    CyclicFactor (f i) a := by
  obtain ⟨b,hb,g⟩ := p.carried i
  exact p.row_unique hb m (g.subset e) h ▸ g

theorem progress {d} (m : a ∈ rows) (h : d ∈ a) : ∃ i, d ∈ f i := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (p.parts.mem_iff.mp (List.mem_flatten.mpr ⟨_,m,h⟩))
  exact ⟨j,hj⟩

end Packing
end ConvexOrthogonal.Oracle.Seam
