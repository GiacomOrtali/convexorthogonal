import ConvexOrthogonal.PlaneGraphs.OuterRotation

/-!
# §3.4, co:14. Transporting vertex rotations to facial walks

The only comparison between the two embeddings is a permutation of edge
labels and agreement of the *local* rotations, allowing a single common
reflection. Reorientation is independent at each edge. No agreement of
faces, angles or bends is postulated.
-/
namespace ConvexOrthogonal.Plane.Outer

structure Labels (E : Type) where
  edge : Equiv.Perm E
  direction : E → Bool
  reflected : Bool

namespace Labels
variable {E : Type} (r : Labels E) {G H : Plane E}

def port (d : Dart E) : Dart E := (r.edge d.1,d.2 ^^ r.direction d.1)

/-- The vertex part of Whitney uniqueness, including relabelling of
parallel edges when necessary. -/
structure Aligned (G H : Plane E) : Prop where
  edges : (G.edges.map r.edge).Perm H.edges
  vertices : ∀ l ∈ G.vertices, ∃ v ∈ H.vertices, (order r.reflected (l.map r.port)).IsRotated v

theorem port_injective : Function.Injective r.port := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  have eq := Prod.mk.inj h
  obtain rfl : e = f := r.edge.injective eq.1
  simp at eq
  exact congrArg (Prod.mk e) eq

theorem port_twin (d : Dart E) : r.port d.twin = (r.port d).twin := by
  rcases d with ⟨e,b⟩
  cases b <;> cases he : r.direction e <;> simp [port,Dart.twin,he]

variable [DecidableEq E]

/-- Reflection sends a sector to the one on the other side of its
incident dart. It also reverses the traversal of its edge. -/
def rename (H : Plane E) : Renaming E where
  edge := r.edge
  direction := fun e => r.direction e ^^ r.reflected
  corner := fun d => if r.reflected then rotation H (r.port d) else r.port d
  mirror := r.reflected

theorem rename_dart (H : Plane E) (d : Dart E) :
    (r.rename H).dart d = if r.reflected then (r.port d).twin else r.port d := by
  rcases d with ⟨e,b⟩
  cases b <;> cases he : r.direction e <;> cases hr : r.reflected <;>
    simp [Renaming.dart, rename, port, Dart.twin, he, hr]

theorem dart_injective (H : Plane E) : Function.Injective (r.rename H).dart := by
  intro d e h
  rw [rename_dart,rename_dart] at h
  apply r.port_injective
  split at h
  · have eq := congrArg Dart.twin h
    simpa [Dart.twin] using eq
  · exact h

theorem item_injective (H : Plane E) : Function.Injective (r.rename H).item := by
  have c : Function.Injective (r.rename H).corner := by
    cases hr : r.reflected
    · simpa [rename,hr] using r.port_injective
    · simpa [rename,hr,Function.comp_def] using (rotation H).injective.comp r.port_injective
  intro i j h
  cases i <;> cases j <;> simp [Renaming.item] at h
  · exact congrArg Sum.inl (c h)
  · exact congrArg Sum.inr (r.dart_injective H h)

variable {r}

theorem Aligned.act (h : r.Aligned G H) (pg : G.Partitions) (ph : H.Partitions)
    {d} (hd : d ∈ darts G.edges) :
    if r.reflected then rotation H (r.port (rotation G d)) = r.port d
    else rotation H (r.port d) = r.port (rotation G d) := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp (pg.vertices.mem_iff.mpr hd)
  obtain ⟨v,hv,hr⟩ := h.vertices _ hl
  have a := vertex_cycle pg hl
  have b := vertex_cycle ph hv
  split
  next he =>
    rw [order,ite_eq_left he] at hr
    exact a.conjugate_reverse b hr hm
  next he =>
    rw [order,ite_eq_right he] at hr
    exact a.conjugate b hr hm

theorem Aligned.vertex (h : r.Aligned G H) (ph : H.Partitions)
    {l} (hl : l ∈ G.vertices) :
    ∃ v ∈ H.vertices, (l.map (r.rename H).corner).Perm v := by
  obtain ⟨v,hv,hr⟩ := h.vertices _ hl
  refine ⟨v,hv,?_⟩
  cases he : r.reflected
  · simpa [rename,order,he] using hr.perm
  · have perm : (l.map r.port).Perm v := by
      have hh := hr.perm
      simp only [order,he,↓reduceIte] at hh
      exact (List.reverse_perm _).symm.trans hh
    have eq := vertex_cycle ph hv
    have heq := (perm.map (rotation H)).trans ((show (v.map (rotation H)).Perm v by
      rw [eq]; exact List.rotate_perm v 1))
    simpa [rename,he,List.map_map,Function.comp_def] using heq

omit [DecidableEq E] in
private theorem twin_mem {l} (pg : G.Partitions) (hl : l ∈ G.outer :: G.inner)
    {d} (hd : Sum.inr d ∈ items l) : d.twin ∈ darts G.edges := by
  have hm : d ∈ l := by simpa [items] using hd
  have he := pg.walks.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hm⟩)
  simpa [mem_darts,Dart.twin] using he

/-- The order on the alternating list is transported forwards or backwards
according to the one global reflection flag. -/
theorem Aligned.cycle (h : r.Aligned G H) (pg : G.Partitions) (ph : H.Partitions)
    (fg : G.FollowsRotation) {l} (hl : l ∈ G.outer :: G.inner) :
    Cycle (itemStep (rotation H ∘ Dart.twin))
      (order r.reflected ((items l).map (r.rename H).item)) := by
  have c := cycle_items (face_cycle pg fg hl)
  unfold order
  split
  next mir =>
    apply c.transport_reverse
    intro i hi
    cases i with
    | inl d =>
      change itemStep _ (.inr ((r.rename H).dart d)) = Sum.inl ((r.rename H).corner d)
      rw [rename_dart]
      simp [mir,itemStep,Dart.twin,rename]
    | inr d =>
      have he := h.act pg ph (twin_mem pg hl hi)
      rw [ite_eq_left mir,r.port_twin] at he
      change Sum.inr ((r.rename H).corner (rotation G d.twin)) = Sum.inr ((r.rename H).dart d)
      rw [rename_dart]
      simp [mir,rename,he]
  next mir =>
    apply c.transport
    intro i hi
    cases i with
    | inl d =>
      change Sum.inr ((r.rename H).corner d) = Sum.inr ((r.rename H).dart d)
      rw [rename_dart]
      simp [mir,rename]
    | inr d =>
      have he := h.act pg ph (twin_mem pg hl hi)
      rw [ite_eq_right mir,r.port_twin] at he
      change Sum.inl (rotation H ((r.rename H).dart d).twin) =
        Sum.inl ((r.rename H).corner (rotation G d.twin))
      rw [rename_dart]
      simp [mir,rename,he]

/-- A single common edge traversal identifies a whole face, including
the locations of the sectors, for either orientation. -/
theorem Aligned.walk (h : r.Aligned G H) (pg : G.Partitions) (ph : H.Partitions)
    (fg : G.FollowsRotation) (fh : H.FollowsRotation)
    {l v} (hl : l ∈ G.outer :: G.inner) (hv : v ∈ H.outer :: H.inner)
    {d} (hd : d ∈ l) (he : (r.rename H).dart d ∈ v) : (r.rename H).Walk l v := by
  have nd := (List.nodup_flatten.mp (pg.walks.nodup_iff.mpr pg.darts_nodup)).1 _ hl
  have ne := (List.nodup_flatten.mp (ph.walks.nodup_iff.mpr ph.darts_nodup)).1 _ hv
  have nr := (items_nodup nd).map (r.item_injective H)
  have no : (order r.reflected ((items l).map (r.rename H).item)).Nodup := by
    unfold order
    split <;> simp [nr]
  have mem : Sum.inr ((r.rename H).dart d) ∈ (items l).map (r.rename H).item :=
    List.mem_map.mpr ⟨Sum.inr d,by simp [items,hd],rfl⟩
  have hd' : Sum.inr ((r.rename H).dart d) ∈ order r.reflected ((items l).map (r.rename H).item) := by
    unfold order
    split <;> simp [mem]
  have e := (h.cycle pg ph fg hl).intersect (cycle_items (face_cycle ph fh hv))
    no (items_nodup ne) hd' (by simp [items,he])
  apply split_rotation
  change _ ~r order r.reflected (items v)
  unfold order at e ⊢
  split at e
  next mir => rw [ite_eq_left mir]; exact List.isRotated_reverse_comm_iff.mp e
  next mir => rw [ite_eq_right mir]; exact e

end Labels
end ConvexOrthogonal.Plane.Outer
