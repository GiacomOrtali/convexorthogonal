import ConvexOrthogonal.PlaneGraphs.IndexScatter
import ConvexOrthogonal.PlaneGraphs.SubIndex

/-!
§§3.2 and 6. Write a flag for each forward outer dart once and
read the slot count by edge number whenever expanding a face.
-/
namespace ConvexOrthogonal
namespace Indexing
variable {n : ℕ}

def flags (xs : List (Fin n)) := scatter false (xs.map (·,true))

theorem flagged (xs : List (Fin n)) (x : Fin n) : (flags xs)[x] = true ↔ x ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [flags,scatter]
  | append_singleton ys y ih =>
    have step : flags (ys ++ [y]) = (flags ys).set y true := by simp [flags,scatter]
    rw [step]
    by_cases h : y = x
    · simp [h]
    have ne : y.val ≠ x.val := fun e => h (Fin.ext e)
    simpa [ne,Ne.symm h] using ih

end Indexing
namespace Plane
open Indexing
variable {E : Type} {G : Plane E}

abbrev Numbers (G : Plane E) := Address G.edges G.edges.length

def marks (a : G.Numbers) : List (Fin G.edges.length) :=
  (G.outer.filter Prod.snd).map (fun d => a.tag d.1)

theorem marked (part : G.Partitions) (a : G.Numbers) (e : E) (he : e ∈ G.edges) :
    (flags (marks a))[a.tag e] = true ↔ (e,true) ∈ G.outer := by
  rw [flagged,marks,List.mem_map]
  constructor
  · rintro ⟨⟨d,b⟩,h,k⟩
    obtain ⟨h,rfl⟩ := List.mem_filter.mp h
    have mem := (mem_darts _ _).mp (part.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,h⟩))
    obtain rfl := a.unique _ mem _ he k
    exact h
  · exact fun h => ⟨(e,true),List.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

def expandAt (pos : E → List ℕ) (d : Dart E) : List (SubDart E) :=
  .inl d :: (if d.2 then (pos d.1).reverse else pos d.1).map (fun i => .inr (d.1,i,d.2))

def cached (a : G.Numbers) : Layout (SubDart E) :=
  let outer := flags (marks a)
  let pos := fun e => List.range (if outer[a.tag e] then 5 else 1)
  { real := G.vertices.map (List.map Sum.inl)
    virtual := G.edges.flatMap (fun e => (pos e).map (virtualPair e))
    inner := G.inner.map (List.flatMap (expandAt pos))
    outer := G.outer.flatMap (expandAt pos) }

variable [DecidableEq E]

theorem cached_eq (part : G.Partitions) (a : G.Numbers) : cached a = G.subdivision := by
  let pos := fun e => List.range (if (flags (marks a))[a.tag e] then 5 else 1)
  have pe (e : E) (he : e ∈ G.edges) : pos e = G.positions e := by
    simp only [pos,positions,slots,marked part a e he]
  have fe (l : List (Dart E)) (hl : l ∈ G.outer :: G.inner) :
      l.flatMap (expandAt pos) = l.flatMap G.visit := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro d hd
    have mem := (mem_darts _ _).mp (part.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,hl,hd⟩))
    simp [expandAt,visit,pe _ mem]
  have ve : G.edges.flatMap (fun e => (pos e).map (virtualPair e)) =
      G.subdivision.virtual := by
    simp only [subdivision,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left (fun e h => by rw [pe e h]))
  have ie : G.inner.map (List.flatMap (expandAt pos)) = G.subdivision.inner :=
    List.map_congr_left (fun l h => fe l (List.mem_cons_of_mem _ h))
  change Layout.mk G.subdivision.real
    (G.edges.flatMap (fun e => (pos e).map (virtualPair e)))
    (G.inner.map (List.flatMap (expandAt pos))) (G.outer.flatMap (expandAt pos)) = _
  rw [ve,ie,fe _ List.mem_cons_self]
  rfl

end Plane
end ConvexOrthogonal
