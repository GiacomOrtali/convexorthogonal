import ConvexOrthogonal.PlaneGraphs.SolverFinal
import ConvexOrthogonal.PlaneGraphs.AllEmbeddings

/-! §3.4 co:14. Generate every reoriented input with one marked-dart
array. List comparisons in deletion are charged to the current row,
including a test for the end of each compared row. -/
namespace ConvexOrthogonal.Plane.Outer.Batch
open Report
variable {E : Type} [DecidableEq E] {G : Plane E}

abbrev Face (G : Plane E) := {l // l ∈ G.outer :: G.inner}

def visits (G : Plane E) : List (Face G) := (G.outer :: G.inner).attach

def bits (l : List (Dart E)) (e : E) := (mark l).2 (e,false)

theorem bits_eq (l : List (Dart E)) : bits l = flipAt l := by
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [bits,Report.marked,flipAt]

def remove (l : List (Dart E)) : List (List (Dart E)) → ℕ × List (List (Dart E))
  | [] => (1,[])
  | v :: vs =>
    let k := 4 + 4*v.length
    if v = l then (k,vs)
    else let h := remove l vs; (k + h.1,v :: h.2)

theorem remove_spec (l : List (Dart E)) (vs : List (List (Dart E))) :
    (remove l vs).2 = vs.erase l ∧
    (remove l vs).1 ≤ 1 + 4*vs.length + 4*vs.flatten.length := by
  induction vs with
  | nil => simp [remove]
  | cons v vs ih =>
    by_cases h : v = l
    · subst v
      simp only [remove,ite_true,List.erase_cons_head,List.length_cons,List.flatten_cons,
        List.length_append,true_and]
      omega
    · have a : ¬(v == l) = true := by simp [h]
      simp only [remove,ite_eq_right h,List.erase_cons_tail a,ih.1,
        List.length_cons,List.flatten_cons,List.length_append,true_and]
      omega

/-- Two operations for a row header, five for each read, lookup,
orientation update and output. -/
def orient (p : E → Bool) : List (List (Dart E)) → ℕ × List (List (Dart E))
  | [] => (1,[])
  | v :: vs =>
    let h := orient p vs
    (2 + 5*v.length + h.1,v.map (Dart.switch p) :: h.2)

omit [DecidableEq E] in
theorem orient_spec (p : E → Bool) (vs : List (List (Dart E))) :
    (orient p vs).2 = vs.map (List.map (Dart.switch p)) ∧
    (orient p vs).1 = 1 + 2*vs.length + 5*vs.flatten.length := by
  induction vs with
  | nil => simp [orient]
  | cons v vs ih =>
    simp only [orient,ih.1,ih.2,List.length_cons,List.flatten_cons,List.map_cons,
      List.length_append,true_and]
    omega

def build (G : Plane E) (l : List (Dart E)) : ℕ × Plane E :=
  let markOut := mark l
  let p := fun e => markOut.2 (e,false)
  let rest := remove l (G.outer :: G.inner)
  let vs := orient p G.vertices
  let fs := orient p rest.2
  (10 + 2*G.edges.length + markOut.1 + rest.1 + vs.1 + fs.1 + 5*l.length,
    ⟨G.edges,vs.2,fs.2,l.map (Dart.switch p)⟩)

theorem build_eq (G : Plane E) (l : List (Dart E)) : (build G l).2 = G.trial l := by
  have b : (fun e => (mark l).2 (e,false)) = flipAt l := bits_eq l
  simp only [build,b,(orient_spec _ _).1,(remove_spec _ _).1]
  rfl

theorem build_bound (h : Source G) (l : Face G) :
    (build G l.1).1 ≤ 120*G.vertices.length := by
  have n := vertices_positive h.part (h.nonempty _ List.mem_cons_self)
  have m := h.part.max_edges h.upper
  have v := h.part.vertices.length_eq
  have f := h.part.walks.length_eq
  have faces := face_count h.part h.upper h.euler
  rw [darts_length] at v f
  have eq := List.perm_cons_erase l.2
  have p := eq.length_eq.symm
  have q := eq.flatten.length_eq.symm
  rw [List.flatten_cons,List.length_append] at q
  rw [List.length_cons] at p
  have t := (remove_spec l.1 (G.outer :: G.inner)).2
  simp only [build,mark_count,(orient_spec _ _).2,(remove_spec _ _).1]
  omega

theorem domain (h : Source G) (l : Face G) : Domain (build G l.1).2 := by
  rw [build_eq]
  have r := h.ready l.2
  exact ⟨r.part,r.rot,r.conn,r.nonempty,r.degree,r.upper,r.orient,r.euler⟩

theorem vertex_count (G : Plane E) (l : Face G) :
    (build G l.1).2.vertices.length = G.vertices.length := by
  rw [build_eq,trial_length]

end ConvexOrthogonal.Plane.Outer.Batch
