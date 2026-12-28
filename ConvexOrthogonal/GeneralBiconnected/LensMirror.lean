import ConvexOrthogonal.GeneralBiconnected.LensConnected
import ConvexOrthogonal.PlaneGraphs.OuterRotation

/-! §5.2. Reflect a plane embedding without changing edge names or
orientations. Reverse every vertex list and traverse each facial walk in
the opposite direction. These operations preserve all the incidence and
connectivity conditions used for a non-chain child. -/

namespace ConvexOrthogonal.Lens.Mirror
open Plane Plane.Outer
variable {E : Type} {G : Plane E}

def walk (l : List (Dart E)) := (l.map Dart.twin).reverse

def graph (G : Plane E) : Plane E where
  edges := G.edges
  vertices := G.vertices.map List.reverse
  inner := G.inner.map walk
  outer := walk G.outer

private theorem rev_perm {A : Type} (ls : List (List A)) :
    (ls.map List.reverse).flatten.Perm ls.flatten := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih => exact (List.reverse_perm l).append ih

private theorem walk_perm (ls : List (List (Dart E))) :
    (ls.map walk).flatten.Perm (ls.flatten.map Dart.twin) := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih =>
    rw [List.flatten_cons,List.map_append]
    exact (List.reverse_perm (l.map Dart.twin)).append ih

private theorem swap_perm (es : List E) :
    ((darts es).map Dart.twin).Perm (darts es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    exact (List.Perm.cons (e,true) (.cons (e,false) ih)).trans (.swap _ _ _)

theorem partitions (hp : G.Partitions) : (graph G).Partitions where
  unique := hp.unique
  vertices := (rev_perm _).trans hp.vertices
  walks := (walk_perm (G.outer :: G.inner)).trans
    ((hp.walks.map Dart.twin).trans (swap_perm _))

private theorem map_next {A B : Type} (f : A → B) {u v : A} {l : List A}
    (h : CyclicNext l u v) : CyclicNext (l.map f) (f u) (f v) := by
  obtain ⟨a,b,rfl,e⟩ := h
  refine ⟨a.map f,b.map f,by simp,?_⟩
  have hh : ((b ++ a ++ [u]).map f).head? = some (f v) := by
    rw [List.head?_map,e]; rfl
  simpa only [List.map_append,List.map_cons,List.map_nil] using hh

theorem follows (h : G.FollowsRotation) : (graph G).FollowsRotation := by
  intro l hl x y step
  change l ∈ (G.outer :: G.inner).map walk at hl
  obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hl
  have orig : CyclicNext l y.twin x.twin := by
    simpa [walk,Function.comp_def,Dart.twin] using map_next Dart.twin step.reverse
  obtain ⟨v,hv,hn⟩ := h l hi _ _ orig
  refine ⟨v.reverse,List.mem_map.mpr ⟨_,hv,rfl⟩,?_⟩
  simpa [Dart.twin] using hn.reverse

theorem connected (h : G.DartConnected) : (graph G).DartConnected := by
  intro x hx y hy
  have mono {a b} (r : G.DartStep a b) : (graph G).DartStep a b := by
    rcases r with ⟨v,hv,ha,hb⟩ | he
    · exact .inl ⟨v.reverse,List.mem_map.mpr ⟨_,hv,rfl⟩,by simp [ha],by simp [hb]⟩
    · exact .inr he
  have trans (a b) (path : Relation.EqvGen G.DartStep a b) :
      Relation.EqvGen (graph G).DartStep a b := by
    induction path with
    | rel _ _ e => exact .rel _ _ (mono e)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  exact trans x y (h _ hx _ hy)

theorem nonchain (h : NonChain G) : NonChain (graph G) := by
  rcases h with hn | ⟨v,hv,hv'⟩
  · left; simp [graph,hn]
  · exact .inr ⟨v.reverse,List.mem_map.mpr ⟨_,hv,rfl⟩,by simpa⟩

variable [DecidableEq E] {l : List (Dart E)} {x : Dart E}

theorem mem_vertex (hp : G.Partitions) (hv : l ∈ G.vertices) :
    rotation G x ∈ l ↔ x ∈ l := by
  have h := vertex_cycle hp hv
  have e : (l.map (rotation G)).Perm l := by rw [h]; exact List.rotate_perm _ _
  rw [← e.mem_iff]
  simp

theorem mem_face (hp : G.Partitions) (hf : G.FollowsRotation)
    (hl : l ∈ G.outer :: G.inner) (hx : x ∈ walk l) : rotation G x ∈ l := by
  have h : rotation G x ∈ (walk l).map (rotation G) := List.mem_map_of_mem hx
  rw [walk,List.map_reverse,List.map_map,face_cycle hp hf hl] at h
  simpa using h

theorem simple_map (hp : G.Partitions) {a b : List (Dart E)}
    (hs : G.SimpleFace a) (hm : ∀ x ∈ b, rotation G x ∈ a) :
    (graph G).SimpleFace b := by
  intro v hv x hx y hy xb yb
  obtain ⟨v,hi,rfl⟩ := List.mem_map.mp hv
  apply (rotation G).injective
  exact hs v hi _ ((mem_vertex hp hi).mpr (List.mem_reverse.mp hx))
    _ ((mem_vertex hp hi).mpr (List.mem_reverse.mp hy)) (hm x xb) (hm y yb)

theorem simple_inner (hp : G.Partitions) (hf : G.FollowsRotation)
    (hs : ∀ l ∈ G.inner, G.SimpleFace l) :
    ∀ l ∈ (graph G).inner, (graph G).SimpleFace l := by
  intro l hl
  obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hl
  exact simple_map hp (hs l hi) (fun _ => mem_face hp hf (List.mem_cons_of_mem _ hi))

end ConvexOrthogonal.Lens.Mirror
