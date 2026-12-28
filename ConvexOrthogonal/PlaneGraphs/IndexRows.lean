import ConvexOrthogonal.PlaneGraphs.IndexScatter

/-! §§3.2 and 6. Construct both directions of an incidence table. -/
namespace ConvexOrthogonal.Indexing
variable {D R T C : Type} {m n : ℕ}

def render (rs : List R) (f : R → T) : Vector T rs.length :=
  ⟨(rs.map f).toArray, by simp⟩

theorem rendered (rs : List R) (f : R → T) (i : Fin rs.length) :
    (render rs f)[i] = f (rs.get i) := by
  simp [render]

def inverseRows (rs : Vector (List C) m) : List (C × Fin m) :=
  (List.finRange m).flatMap (fun i => rs[i].map (·,i))

theorem inverse_record (rs : Vector (List C) m) (x : C) (i : Fin m) :
    (x,i) ∈ inverseRows rs ↔ x ∈ rs[i] := by
  simp [inverseRows]

def lookupRows (rs : Vector (List (Fin n)) m) (pos : 0 < m) : Vector (Fin m) n :=
  scatter ⟨0,pos⟩ (inverseRows rs)

theorem lookup_record (rs : Vector (List (Fin n)) m) (pos : 0 < m)
    (owner : Fin n → Fin m) (mem : ∀ x i, x ∈ rs[i] ↔ owner x = i) (x : Fin n) :
    (lookupRows rs pos)[x] = owner x := by
  apply read_scatter _ ((inverse_record rs x _).mpr ((mem x _).mpr rfl))
  intro i hi
  exact ((mem x i).mp ((inverse_record _ _ _).mp hi)).symm

theorem rendered_rows {ds : List D} (rs : List R) (row : R → List D)
    (unique : ds.Nodup) (perm : (rs.flatMap row).Perm ds)
    (key : D → Fin ds.length) (ok : ∀ i, key (ds.get i) = i) (pos : 0 < rs.length) :
    let a := render rs (fun r => (row r).map key)
    let b := lookupRows a pos
    (∀ i : Fin rs.length, a[i].map ds.get = row (rs.get i)) ∧ (∀ i : Fin rs.length, a[i].Nodup) ∧
      ∀ (c : Fin ds.length) (i : Fin rs.length), c ∈ a[i] ↔ b[c] = i := by
  intro a b
  obtain ⟨ls,own,names,vnd,vmem⟩ := rows rs row unique perm
  have eq (i : Fin rs.length) : a[i] = ls i := by
    unfold a
    rw [rendered, ← names, List.map_map]
    rw [show key ∘ ds.get = id from funext ok,List.map_id]
  have mem (x i) : x ∈ a[i] ↔ own x = i := by rw [eq,vmem]
  refine ⟨fun i => by rw [eq,names],fun i => by rw [eq]; exact vnd i,fun x i => ?_⟩
  rw [mem,show b[x] = own x from lookup_record a pos own mem x]

end ConvexOrthogonal.Indexing
