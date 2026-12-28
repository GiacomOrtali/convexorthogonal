import ConvexOrthogonal.PlaneGraphs.IndexTables

/-!
§§3.2 and 6. Record visits for the executable incidence tables.

Use one unit for reading or writing a record, including indexed
addressing. A row header is separate from its entries. For a table
of updates charge initialization, creation of the update records
and scattering them. The work bound counts the actual lengths of
the update streams, including both directions of cyclic links.
-/
namespace ConvexOrthogonal
namespace Indexing
variable {D R C : Type} {n : ℕ}

theorem record_count {ds : List D} (a : Address ds n) :
    a.records.length = ds.length := by simp [Address.records]

theorem inverse_count (rs : List R) (row : R → List D) (key : D → C) :
    (inverseRows (render rs (fun x => (row x).map key))).length =
      (rs.flatMap row).length := by
  let v := render rs (fun x => (row x).map key)
  have aux (is : List (Fin rs.length)) :
      (is.flatMap (fun i => v[i].map (·,i))).length =
        ((is.map rs.get).flatMap row).length := by
    induction is with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.flatMap_cons,
        List.length_append,List.length_map,show v[i] = _ from rendered _ _ _,List.length_map]
  exact (aux (List.finRange _)).trans (by rw [List.map_get_finRange])

theorem rotation_count (rs : List R) (row : R → List D) (key : D → C) :
    (rotations (render rs (fun x => (row x).map key))).length =
      (rs.flatMap row).length := by
  let v := render rs (fun x => (row x).map key)
  have aux (is : List (Fin rs.length)) :
      (is.flatMap (fun i => links v[i])).length =
        ((is.map rs.get).flatMap row).length := by
    induction is with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.flatMap_cons,
        List.length_append,links_length,show v[i] = _ from rendered _ _ _,List.length_map]
  exact (aux (List.finRange _)).trans (by rw [List.map_get_finRange])

end Indexing

namespace Layout
open Indexing
variable {D : Type} (G : Layout D) {n : ℕ}

/-- Flatten and freeze names, create the decoder, render rows and
kinds, invert the two partitions, rotate each face in both directions
and name the slots charged by the bend objective. -/
def tableWork (a : Address G.vertices.flatten n) (pos : 0 < G.corners) : ℕ :=
  let key := a.translate (a.table pos)
  let vc := render G.vertices (fun r => r.map key)
  let fc := render G.faces (fun r => r.2.map key)
  let ps := G.virtual.flatMap (fun p => [p.1,p.2])
  let start := G.vertices.length + 4*G.corners + n + 4*a.records.length
  let renderV := 3*G.vertices.length + 3*G.corners
  let renderF := 6*G.faces.length + 3*(G.faces.flatMap Prod.snd).length
  let inverseV := G.vertices.length + G.corners + 5*(inverseRows vc).length
  let inverseF := G.faces.length + G.corners + 5*(inverseRows fc).length
  let cycles := G.faces.length + 2*G.corners + 14*(rotations fc).length
  let paid := G.virtual.length + 5*ps.length
  start + renderV + renderF + inverseV + inverseF + cycles + paid

theorem table_work (a : Address G.vertices.flatten n) (pos : 0 < G.corners)
    (part : (G.faces.flatMap Prod.snd).Perm G.vertices.flatten) :
    G.tableWork a pos ≤ n + 48*G.nodes := by
  have ps : (G.virtual.flatMap (fun p => [p.1,p.2])).length ≤ G.corners := by
    unfold corners vertices
    rw [List.flatten_append,List.length_append]
    exact Nat.le_add_left _ _
  have pairs : (G.virtual.flatMap (fun p => [p.1,p.2])).length = 2*G.virtual.length := by
    generalize G.virtual = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + _ = 2*(vs.length+1)
      omega
  let k := a.translate (a.table pos)
  have iv := inverse_count G.vertices id k
  have vf : (G.vertices.flatMap id).length = G.corners := by simp [corners]
  have iff' := inverse_count G.faces Prod.snd k
  have rc := rotation_count G.faces Prod.snd k
  have t := part.length_eq
  have records := record_count a
  unfold tableWork nodes
  dsimp only
  erw [iv,iff',rc]
  unfold corners at *
  omega

end Layout
end ConvexOrthogonal
