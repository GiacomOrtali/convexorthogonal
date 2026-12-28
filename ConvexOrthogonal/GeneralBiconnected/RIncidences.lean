import ConvexOrthogonal.GeneralBiconnected.StarSize

/-! §§5.4–5.6. Treat each occurrence of a reference edge in the
face of type O as a dart. A mask is indexed by the opposite face.
Multiple edges with the same two faces lead to a single ordered pair. -/
namespace ConvexOrthogonal.Plane
open Finset MessageBounds
variable {E : Type} [DecidableEq E] {G : Plane E}

def faceSet (G : Plane E) := (G.outer :: G.inner).toFinset

/-- The mask on f following the reversal of a neighboring face is
prepared once per distinct neighbor, not once per occurrence. -/
def neighbors (G : Plane E) (f : List (Dart E)) :=
  G.faceSet.filter fun g => g ≠ f ∧ ∃ x ∈ f, x.twin ∈ g

private theorem unique_face {A : Type} {v w : List A} {x : A} {vs : List (List A)}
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

theorem Partitions.neighbors_le (p : G.Partitions) (f : List (Dart E)) :
    (G.neighbors f).card ≤ f.length := by
  let s := G.neighbors f
  have pick : ∀ g ∈ s, ∃ x ∈ f, x.twin ∈ g := fun g h => (mem_filter.mp h).2.2
  have nd := p.walks.symm.nodup (Plane.darts_nodup _ p.unique)
  have unique {g h : List (Dart E)} (a : g ∈ s) (b : h ∈ s)
      {d} (i : d ∈ g) (j : d ∈ h) : g = h := by
    have ag := List.mem_toFinset.mp (mem_filter.mp a).1
    have bh := List.mem_toFinset.mp (mem_filter.mp b).1
    exact unique_face nd ag bh i j
  let a : {g // g ∈ s} → Dart E := fun g => (pick g.val g.property).choose
  have data (g : {g // g ∈ s}) : a g ∈ f ∧ (a g).twin ∈ g.val :=
    (pick g.val g.property).choose_spec
  have hinj : Function.Injective a := by
    intro g h e
    exact Subtype.ext (unique g.property h.property (data g).2 (by rw [e]; exact (data h).2))
  have sub : s.attach.image a ⊆ f.toFinset := by
    intro x hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (data g).1
  have bd := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ hinj,card_attach] at bd
  exact bd

private theorem sum_rows {A : Type} [DecidableEq A] (xs : List (List A))
    (h : xs.flatten.Nodup) (pos : ∀ f ∈ xs, f ≠ []) :
    (∑ f ∈ xs.toFinset, f.toFinset.card) = xs.flatten.length := by
  induction xs with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (pos f List.mem_cons_self)
    have notin : f ∉ fs.toFinset := fun m =>
      h.2.2 x hx x (List.mem_flatten.mpr ⟨_,List.mem_toFinset.mp m,hx⟩) rfl
    rw [List.toFinset_cons,sum_insert notin,List.toFinset_card_of_nodup h.1,
      ih h.2.1 (fun _ hm => pos _ (List.mem_cons_of_mem _ hm)),List.flatten_cons,List.length_append]

theorem Partitions.face_sum (p : G.Partitions) (pos : ∀ f ∈ G.outer :: G.inner, f ≠ []) :
    (∑ f ∈ G.faceSet, f.toFinset.card) = 2*G.edges.length := by
  rw [faceSet,sum_rows _ (p.walks.symm.nodup (Plane.darts_nodup _ p.unique)) pos,
    p.walks.length_eq,darts_length]

theorem Partitions.face_card (p : G.Partitions) {f} (h : f ∈ G.faceSet) :
    f.toFinset.card = f.length :=
  List.toFinset_card_of_nodup ((List.nodup_flatten.mp
    (p.walks.symm.nodup (Plane.darts_nodup _ p.unique))).1 _ (List.mem_toFinset.mp h))

def baseNumber (G : Plane E) := 1 + G.faceSet.card + ∑ f ∈ G.faceSet, (G.neighbors f).card

def baseWork (G : Plane E) :=
  G.edges.length^2 + (∑ f ∈ G.faceSet, G.edges.length * (f.toFinset.card + 1)) +
    ∑ f ∈ G.faceSet, (G.neighbors f).card * (G.edges.length * (1 + f.toFinset.card))

theorem Partitions.bases (p : G.Partitions) (pos : ∀ f ∈ G.outer :: G.inner, f ≠ []) :
    G.baseNumber ≤ 1 + 4*G.edges.length ∧
    G.baseWork ≤ 7*G.edges.length^2 + G.edges.length*(∑ f ∈ G.faceSet, f.toFinset.card^2) := by
  have h (f) (hf : f ∈ G.faceSet) : 0 < f.toFinset.card := by
    rw [p.face_card hf]
    exact List.length_pos_iff.mpr (pos _ (List.mem_toFinset.mp hf))
  have b (f) (hf : f ∈ G.faceSet) : (G.neighbors f).card ≤ f.toFinset.card := by
    rw [p.face_card hf]
    exact p.neighbors_le f
  exact ⟨base_count _ _ _ _ (p.face_sum pos) h b,MessageBounds.bases _ _ _ _ (p.face_sum pos) h b⟩

end ConvexOrthogonal.Plane
