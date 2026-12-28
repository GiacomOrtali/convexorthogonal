import ConvexOrthogonal.SeriesParallel.BoundaryNames
import ConvexOrthogonal.PlaneGraphs.Size

/-! §4.1 le:boundary-faces. In the case with only two vertices
all facial cycles are digons, by the total length and Euler's
identity. This case does not require the external theorem. -/
namespace ConvexOrthogonal.Boundary.Names
open Plane Plane.Outer
variable {E V W : Type} {B : Incidence W E} {ends : E → V × V} {edges : E → Prop}
    {G : Plane E} (n : Names B ends edges) (r : B.Rows G)

private theorem distinct {α : Type} (ls : List (List α))
    (h : ls.flatten.Nodup) (ne : ∀ l ∈ ls, l ≠ []) : ls.Nodup := by
  induction ls with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (ne l List.mem_cons_self)
    rw [List.flatten_cons,List.nodup_append] at h
    exact List.nodup_cons.mpr ⟨fun e => h.2.2 i m i (List.mem_flatten.mpr ⟨l,e,m⟩) rfl,
      ih h.2.1 (fun _ z => ne _ (List.mem_cons_of_mem _ z))⟩

include n r in
theorem vertices [Fintype W] : G.vertices.length ≤ Fintype.card W := by
  classical
  have nd : G.vertices.Nodup := by
    refine distinct _ (r.part.vertices.symm.nodup (darts_nodup _ r.part.unique)) ?_
    intro l m
    obtain ⟨v,rfl⟩ := r.complete l m
    obtain ⟨_,p⟩ := n.used v
    obtain ⟨_,_,d,hd,base,_⟩ := n.lift p
    exact List.ne_nil_of_mem ((r.occ v d).mpr ⟨hd,base⟩)
  have sub : G.vertices ⊆ Finset.univ.toList.map r.row := by
    intro l hl
    obtain ⟨v,rfl⟩ := r.complete l hl
    exact List.mem_map.mpr ⟨v,by simp,rfl⟩
  simpa using nd.length_le_of_subset sub

include r
theorem different {l : List (Dart E)} {i j : Dart E}
    (m : l ∈ G.outer :: G.inner) (s : CyclicNext l i j) : B.base i ≠ B.base j := by
  obtain ⟨v,mv,h⟩ := r.rot _ m _ _ s
  obtain ⟨w,rfl⟩ := r.complete _ mv
  have hi : i.twin ∈ r.row w := by obtain ⟨_,_,e,_⟩ := h; simp [e]
  have hj : j ∈ r.row w := by
    obtain ⟨_,_,e,_⟩ := h.reverse
    rw [← List.mem_reverse,e]; simp
  have a := (r.occ w _).mp hi
  have b := (r.occ w _).mp hj
  exact fun eq => B.loopless i a.1 (eq.trans (b.2.trans a.2.symm))

theorem face_size (l) (m : l ∈ G.outer :: G.inner) : 2 ≤ l.length := by
  cases l with
  | nil => exact (r.nonempty _ m rfl).elim
  | cons i l =>
    cases l with
    | nil => exact (different r m (i:=i) (j:=i) ⟨[],[],rfl,rfl⟩ rfl).elim
    | cons => simp

private theorem floor_len (ls : List (List (Dart E))) (sub : ls ⊆ G.outer :: G.inner) :
    2 * ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have := face_size r l (sub List.mem_cons_self)
    have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.length_cons,List.flatten_cons,List.length_append]
    omega

include n in
theorem digon [Fintype W] (small : Fintype.card W ≤ 2)
    (l : List (Dart E)) (m : l ∈ G.outer :: G.inner) :
    l.length = 2 ∧ G.SimpleFace l := by
  have len : l.length = 2 := by
    have size := vertices n r
    have euler := r.euler
    have total := r.part.walks.length_eq
    rw [darts_length] at total
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp m
    have ca := floor_len r a (by rw [e]; exact List.subset_append_left _ _)
    have cb := floor_len r b (by rw [e]; intro i hi; exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    have cnt := congrArg List.length e
    rw [List.length_cons,List.length_append,List.length_cons] at cnt
    rw [e,List.flatten_append,List.length_append,List.flatten_cons,List.length_append] at total
    have := face_size r l m
    omega
  refine ⟨len,?_⟩
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  intro v mv i hi j hj f g
  obtain ⟨w,rfl⟩ := r.complete _ mv
  have eq := ((r.occ _ _).mp hi).2.trans ((r.occ _ _).mp hj).2.symm
  have ne := different r m (i:=x) (j:=y) ⟨[],[y],rfl,rfl⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at f g
  rcases f with rfl|rfl <;> rcases g with rfl|rfl <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

include n in
theorem simple [Fintype W] (ext : External.BiconnectedBoundaries W E)
    (h : NoCut ends edges) (l : List (Dart E)) (m : l ∈ G.outer :: G.inner) :
    2 ≤ l.length ∧ G.SimpleFace l := by
  refine ⟨face_size r l m,?_⟩
  by_cases size : 3 ≤ Fintype.card W
  · exact ext B (n.biconnected h size) r l m
  exact (digon n r (by omega) l m).2

end ConvexOrthogonal.Boundary.Names
