import ConvexOrthogonal.GeneralBiconnected.CutNearest

/-! §§2, 4.5. Index the incidences at real vertices. Insert each
dart at the head of its vertex list in reverse master order. Thus
each bucket has exactly the order used in the definition of a cut.
Only enumeration of the edge list is required. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (j : Addresses V)

abbrev Buckets (E : Type) := Array (Option (List (Dart E)))

def row (a : Buckets E) (v : V) := (j.get a v).getD []

def prepend (D : Data N E V) (a : Buckets E) (x : Dart E) :=
  j.store a (endpoint D x) (x :: row j a (endpoint D x))

def distribute (D : Data N E V) (xs : List (Dart E)) :=
  xs.reverse.foldl (prepend j D) (j.empty (List (Dart E)))

def index (D : Data N E V) (H : Plane E) := distribute j D (darts H.edges)

variable [DecidableEq V]

theorem distributed (D : Data N E V) (xs : List (Dart E)) :
    (distribute j D xs).size = j.size ∧
    ∀ v, row j (distribute j D xs) v = xs.filter (fun x => decide (endpoint D x = v)) := by
  induction xs with
  | nil => exact ⟨Array.size_replicate,fun v => by
      change (j.get (j.empty (List (Dart E))) v).getD [] = []
      rw [j.empty_get]; rfl⟩
  | cons x xs ih =>
    have eq : distribute j D (x :: xs) = prepend j D (distribute j D xs) x := by
      simp [distribute]
    rw [eq,prepend]
    refine ⟨(j.size_store _ _).trans ih.1,?_⟩
    intro v
    rw [List.filter_cons]
    by_cases h : endpoint D x = v
    · subst v
      rw [row,j.same ih.1,ih.2,ite_eq_left (decide_eq_true rfl)]
      rfl
    rw [ite_eq_right (by simpa using h),row,j.other h]
    exact ih.2 v

theorem row_mem (c : Cuts D H) (v : V) (x : Dart E) :
    x ∈ row j (index j D H) v ↔ endpoint D x = v := by
  rw [index,(distributed ..).2]
  simp [mem_darts,c.input.allEdges]

theorem row_bound (c : Cuts D H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (v : V) :
    (row j (index j D H) v).length ≤ 4 := by
  by_cases ne : row j (index j D H) v = []
  · simp [ne]
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨l,m,t⟩ := List.mem_flatten.mp (c.input.part.vertices.mem_iff.mpr
    ((mem_darts z _).mpr (c.input.allEdges _)))
  obtain ⟨w,h⟩ := c.vertices l m
  have eq : v = w := ((row_mem j c v z).mp hz).symm.trans ((h z).mp t)
  have nd : (row j (index j D H) v).Nodup := by
    rw [index,(distributed ..).2]
    exact (darts_nodup _ c.input.part.unique).filter _
  have p := (List.perm_ext_iff_of_nodup nd (Lens.Boundary.nodup c.input.part m)).mpr
    (fun x => by rw [row_mem j c,h,eq]; rfl)
  rw [p.length_eq]
  exact deg l m

end ConvexOrthogonal.SPQR.Cuts
