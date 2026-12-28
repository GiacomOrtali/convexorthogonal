import ConvexOrthogonal.SeriesParallel.Projection

/-! §§4.5, 5.6. A single set of pole specifications works across
all embeddings of an incidence graph. We deliberately allow either
dart to be on the exterior, without reorienting all the other edges
when the embedding changes. -/
namespace ConvexOrthogonal.Plane.Removal
variable {E : Type} {G H : Plane E} {d : Dart E}

/-- Only incidence labels are preserved. No relation between cyclic orders. -/
def SameVertices (H G : Plane E) :=
  ∀ l ∈ G.vertices, ∃ v ∈ H.vertices, l.Perm v

structure Root (E : Type) where
  dart : Dart E
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)

def PoleAt (H : Plane E) (x : Dart E) (u : PoleSpec (Dart E)) :=
  u.outside = [x] ∧ ∃ v ∈ H.vertices, v.Perm (x :: u.inside)

def Root.At (o : Root E) (H : Plane E) :=
  PoleAt H o.dart.twin o.u ∧ PoleAt H o.dart o.v

private theorem unique_list {A : Type} {v w : List A} {x : A} {vs : List (List A)}
    (nd : vs.flatten.Nodup) (hv : v ∈ vs) (hw : w ∈ vs) (hx : x ∈ v) (hy : x ∈ w) : v = w := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp hv with rfl|hv' <;> rcases List.mem_cons.mp hw with rfl|hw'
    · rfl
    · exact (nd.2.2 x hx x (List.mem_flatten.mpr ⟨_,hw',hy⟩) rfl).elim
    · exact (nd.2.2 x hy x (List.mem_flatten.mpr ⟨_,hv',hx⟩) rfl).elim
    · exact ih nd.2.1 hv' hw'

theorem PoleAt.block {l t : List (Dart E)} {u : PoleSpec (Dart E)} (h : PoleAt H d u)
    (part : H.Partitions) (same : SameVertices H G)
    (mem : l ∈ G.vertices) (ord : After l d t) : t.Perm u.inside := by
  obtain ⟨_,a,ha,pa⟩ := h
  obtain ⟨b,hb,pb⟩ := same l mem
  have nd := part.vertices.symm.nodup (darts_nodup _ part.unique)
  have he := unique_list nd ha hb (pa.mem_iff.mpr (List.mem_cons_self ..))
    (pb.mem_iff.mp ord.mem)
  subst b
  exact (ord.perm.symm.trans (pb.trans pa)).cons_inv

theorem Root.At.located {o : Root E} (h : o.At H) (part : H.Partitions)
    (same : SameVertices H G) (r : Removal G o.dart) : r.Located o.u o.v :=
  ⟨h.1.block part same (r.vs.mem_iff.mpr (by simp)) r.atU,
    h.2.block part same (r.vs.mem_iff.mpr (by simp)) r.atV,h.1.1,h.2.1⟩

theorem pole_exists (part : H.Partitions) (deg : ∀ l ∈ H.vertices, 2 ≤ l.length)
    (hd : d ∈ darts H.edges) : ∃ u, PoleAt H d u := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatten.mp (part.vertices.mem_iff.mpr hd)
  have nd := part.vertices.symm.nodup (darts_nodup _ part.unique)
  have ndv : v.Nodup := by
    obtain ⟨i,j,e⟩ := List.mem_iff_append.mp hv
    rw [e,List.flatten_append,List.flatten_cons] at nd
    exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  obtain ⟨a,b,he⟩ := List.mem_iff_append.mp hm
  have perm : v.Perm (d :: (a ++ b)) := he ▸ List.perm_middle
  have n : a ++ b ≠ [] := by
    have := deg v hv
    rw [perm.length_eq,List.length_cons] at this
    intro eq
    rw [eq] at this
    contradiction
  exact ⟨⟨a ++ b,[d],n,by simp,(perm.trans (List.perm_append_comm (l₁ := [d]) (l₂ := a ++ b))).nodup ndv⟩,rfl,v,hv,perm⟩

theorem roots_exist (part : H.Partitions) (deg : ∀ l ∈ H.vertices, 2 ≤ l.length) :
    ∃ roots : List (Root E), roots.map Root.dart = darts H.edges ∧
      (∀ o ∈ roots, o.At H) ∧ roots.length = 2*H.edges.length := by
  have aux (ds : List (Dart E)) (sub : ds ⊆ darts H.edges) :
      ∃ os : List (Root E), os.map Root.dart = ds ∧ ∀ o ∈ os, o.At H := by
    induction ds with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons x xs ih =>
      have mem := sub (List.mem_cons_self ..)
      have ht : x.twin ∈ darts H.edges := (mem_darts _ _).mpr ((mem_darts x _).mp mem)
      obtain ⟨u,hu⟩ := pole_exists part deg ht
      obtain ⟨v,hv⟩ := pole_exists part deg mem
      obtain ⟨os,eq,ha⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      refine ⟨⟨x,u,v⟩ :: os,by simp [eq],?_⟩
      exact List.forall_mem_cons.mpr ⟨⟨hu,hv⟩,ha⟩
  obtain ⟨os,eq,ha⟩ := aux (darts H.edges) (fun _ hx => hx)
  refine ⟨os,eq,ha,?_⟩
  rw [← List.length_map Root.dart,eq]
  generalize H.edges = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    change ([(e,false),(e,true)] ++ darts es).length = _
    rw [List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

end ConvexOrthogonal.Plane.Removal
