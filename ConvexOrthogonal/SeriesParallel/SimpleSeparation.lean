import ConvexOrthogonal.SeriesParallel.Removal

/-! §4.4. A simple face of a graph of minimum degree two cannot
traverse both sides of one edge. Dually, a loop on a simple facial walk
forces a monogon. Both statements concern only the given rotations. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} {G : Plane E} {l : List (Dart E)} {d : Dart E}

private theorem self_step (nd : l.Nodup) (step : CyclicNext l d d) : l = [d] := by
  obtain ⟨a,b,rfl,h⟩ := step
  have ha := (List.nodup_append.mp nd).2.2
  have hb := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  cases b with
  | cons x xs =>
    have eq : x = d := Option.some.inj h
    exact (hb (by simp [eq])).elim
  | nil =>
    cases a with
    | nil => rfl
    | cons x xs =>
      have eq : x = d := Option.some.inj h
      exact (ha _ List.mem_cons_self _ List.mem_cons_self eq).elim

private theorem next_mem {x y : Dart E} (h : CyclicNext l x y) : x ∈ l ∧ y ∈ l := by
  constructor
  · obtain ⟨_,_,rfl,_⟩ := h; simp
  · obtain ⟨_,_,e,_⟩ := h.reverse; rw [← List.mem_reverse,e]; simp

private theorem row_nodup {xs : List (List (Dart E))} (nd : xs.flatten.Nodup)
    (hl : l ∈ xs) : l.Nodup := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hl
  rw [List.flatten_append,List.flatten_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

theorem separate_face (hp : G.Partitions) (hf : G.FollowsRotation)
    (hl : l ∈ G.outer :: G.inner) (hs : G.SimpleFace l)
    (deg : ∀ v ∈ G.vertices, 2 ≤ v.length) : ∀ i ∈ l, i.twin ∉ l := by
  intro i hi ht
  obtain ⟨j,hj,step⟩ := Route.next_exists hi
  obtain ⟨v,hv,turn⟩ := hf _ hl _ _ step
  obtain ⟨a,b⟩ := next_mem turn
  have eq := hs _ hv _ a _ b ht hj
  subst j
  have nd := row_nodup (hp.vertices.symm.nodup (darts_nodup _ hp.unique)) hv
  have bound := deg _ hv
  rw [self_step nd turn] at bound
  contradiction

theorem separate_outer (hp : G.Partitions) (hf : G.FollowsRotation)
    (ho : G.SimpleFace G.outer) (deg : ∀ l ∈ G.vertices, 2 ≤ l.length) :
    ∀ d ∈ G.outer, d.twin ∉ G.outer :=
  separate_face hp hf List.mem_cons_self ho deg

theorem loopless_of_faces (hp : G.Partitions) (hf : G.FollowsRotation)
    (hs : ∀ l ∈ G.outer :: G.inner, G.SimpleFace l)
    (len : ∀ l ∈ G.outer :: G.inner, 2 ≤ l.length) : G.Loopless := by
  intro v hv x hx ht
  obtain ⟨f,hf',hm⟩ := List.mem_flatten.mp (hp.walks.mem_iff.mpr
    (hp.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hv,hx⟩)))
  obtain ⟨y,hy,step⟩ := Route.next_exists hm
  obtain ⟨w,hw,next⟩ := hf f hf' x y step
  obtain ⟨i,hi,turn⟩ := Route.next_exists ht
  have eq := hp.successor_unique (x:=x) ⟨v,hv,turn⟩ ⟨w,hw,next⟩
  subst i
  have he := hs _ hf' _ hv _ hx _ hi hm hy
  subst y
  have nd := row_nodup (hp.walks.symm.nodup (darts_nodup _ hp.unique)) hf'
  have bound := len _ hf'
  rw [self_step nd step] at bound
  contradiction

end ConvexOrthogonal.Plane
