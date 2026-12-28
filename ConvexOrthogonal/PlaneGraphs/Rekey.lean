import ConvexOrthogonal.PlaneGraphs.TrialData
import ConvexOrthogonal.PlaneGraphs.Underlying

/-! §2. Transport an entire embedded skeleton along an injective
renaming of edge identifiers. Extra names are allowed in the new
type, but cannot occur in a vertex or face of the transported map. -/
namespace ConvexOrthogonal
variable {E A V : Type} (f : E → A)

def Dart.rekey (d : Dart E) : Dart A := (f d.1,d.2)

namespace Plane
variable {G : Plane E}

def rekey (G : Plane E) (f : E → A) : Plane A where
  edges := G.edges.map f
  vertices := G.vertices.map (List.map (Dart.rekey f))
  outer := G.outer.map (Dart.rekey f)
  inner := G.inner.map (List.map (Dart.rekey f))

theorem Partitions.rekey (p : G.Partitions) (hf : Function.Injective f) :
    (G.rekey f).Partitions := by
  have eq (es : List E) : (darts es).map (Dart.rekey f) = darts (es.map f) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change ([(e,false),(e,true)] ++ darts es).map _ =
        [(f e,false),(f e,true)] ++ darts (es.map f)
      rw [List.map_append,ih]
      rfl
  have row (ls : List (List (Dart E))) (pp : ls.flatten.Perm (darts G.edges)) :
      (ls.map (List.map (Dart.rekey f))).flatten.Perm (darts (G.rekey f).edges) := by
    have := pp.map (Dart.rekey f)
    rw [List.map_flatten,eq] at this
    exact this
  exact ⟨p.unique.map hf,row _ p.vertices,row _ p.walks⟩

theorem rekey_faces (f : E → A) (pos : ∀ l ∈ G.outer :: G.inner, l ≠ []) :
    ∀ l ∈ (G.rekey f).outer :: (G.rekey f).inner, l ≠ [] := by
  intro l m
  obtain ⟨xs,h,rfl⟩ := List.mem_map.mp
    (show l ∈ (G.outer :: G.inner).map (List.map (Dart.rekey f)) from m)
  simpa using pos xs h

variable (g : A → E) (inv : Function.LeftInverse g f)

include inv in
theorem FollowsRotation.rekey (h : G.FollowsRotation) : (G.rekey f).FollowsRotation := by
  intro l m x y step
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp
    (show l ∈ (G.outer :: G.inner).map (List.map (Dart.rekey f)) from m)
  have both : x ∈ xs.map (Dart.rekey f) ∧ y ∈ xs.map (Dart.rekey f) := by
    obtain ⟨a,b,eq,e⟩ := step
    have t : y ∈ b ++ a ++ [x] := List.mem_of_mem_head? e
    rw [eq]
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at *
    tauto
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp both.1
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp both.2
  have r : Dart.rekey g ∘ Dart.rekey f = id := by
    funext d
    exact Prod.ext (inv _) rfl
  have next := step.map (Dart.rekey g)
  rw [List.map_map,r,List.map_id] at next
  change CyclicNext xs ((Dart.rekey g ∘ Dart.rekey f) u)
    ((Dart.rekey g ∘ Dart.rekey f) v) at next
  rw [r] at next
  obtain ⟨l,m,t⟩ := h _ hxs _ _ next
  exact ⟨_,List.mem_map_of_mem m,t.map (Dart.rekey f)⟩

end Plane
end ConvexOrthogonal
