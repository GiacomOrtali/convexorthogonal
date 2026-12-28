import ConvexOrthogonal.PlaneGraphs.BuildIndex

/-!
# §§3.2 and 6. Scatter records by number

The input representation supplies a number for each original edge.
Only numbers of listed edges must be distinct. Each expanded dart
has a fixed address in the associated block. A direct-address table
translates these addresses into the compact corner indices.
-/
namespace ConvexOrthogonal.Indexing
variable {D T : Type} {n : ℕ}

def freeze (ds : List D) : Vector D ds.length := ⟨ds.toArray,by simp⟩

theorem frozen (ds : List D) (i : Fin ds.length) : (freeze ds)[i] = ds.get i := by
  simp [freeze]

def scatter (v : T) (items : List (Fin n × T)) : Vector T n :=
  items.foldl (fun a z => a.set z.1 z.2) (Vector.replicate n v)

theorem read_scatter (v : T) {items : List (Fin n × T)} {key : Fin n} {value : T}
    (m : (key,value) ∈ items) (agree : ∀ t, (key,t) ∈ items → t = value) :
    (scatter v items)[key] = value := by
  induction items using List.reverseRecOn with
  | nil => contradiction
  | append_singleton us z ih =>
    have step : scatter v (us ++ [z]) = (scatter v us).set z.1 z.2 := by simp [scatter]
    rw [step]
    obtain ⟨k,w⟩ := z
    by_cases h : k = key
    · subst k
      have := agree w (by simp)
      simp [this]
    have ne : k.val ≠ key.val := fun e => h (Fin.ext e)
    have old := ih ((List.mem_append.mp m).resolve_right (by simp [Ne.symm h]))
      (fun t o => agree t (List.mem_append_left _ o))
    simpa [ne] using old

structure Address (ds : List D) (n : ℕ) where
  tag : D → Fin n
  unique : ∀ x ∈ ds, ∀ y ∈ ds, tag x = tag y → x = y

namespace Address
variable {ds : List D} (a : Address ds n)

def records (a : Address ds n) : List (Fin n × Fin ds.length) :=
  ds.mapFinIdx (fun i x h => (a.tag x,⟨i,h⟩))

theorem record (k : Fin n) (i : Fin ds.length) :
    (k,i) ∈ a.records ↔ a.tag (ds.get i) = k := by
  rw [records,List.mem_mapFinIdx]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · intro e
    exact ⟨i.val,i.isLt,Prod.ext e rfl⟩

def table (a : Address ds n) (pos : 0 < ds.length) : Vector (Fin ds.length) n :=
  scatter ⟨0,pos⟩ a.records

def translate (a : Address ds n) (t : Vector (Fin ds.length) n) (x : D) := t[a.tag x]

theorem index (nd : ds.Nodup) (pos : 0 < ds.length) (i : Fin ds.length) :
    a.translate (a.table pos) (ds.get i) = i := by
  apply read_scatter _ ((a.record _ i).mpr rfl)
  intro j hj
  exact nd.injective_get (a.unique _ (List.get_mem ds j) _ (List.get_mem ds i)
    ((a.record _ _).mp hj))

theorem name (nd : ds.Nodup) (pos : 0 < ds.length) {x : D} (m : x ∈ ds) :
    ds.get (a.translate (a.table pos) x) = x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  rw [a.index nd pos]

end Address
end ConvexOrthogonal.Indexing
