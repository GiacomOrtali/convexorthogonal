import ConvexOrthogonal.GeneralBiconnected.LensBoundary
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-! §5.2, le:intrinsic-lens. A non-chain joined to the poles has a
departure from the paired degree-two walk by dart connectivity. -/
namespace ConvexOrthogonal.Lens.Boundary
variable {E : Type} {G : Plane E} {d : Dart E}

private theorem all_outer (hp : G.Partitions) (conn : G.DartConnected)
    (start : d ∈ G.outer) (hn : ∀ i ∈ G.outer, ¬Bad G i) : Plane.darts G.edges ⊆ G.outer := by
  have step (i j) (h : G.DartStep i j) : i ∈ G.outer ↔ j ∈ G.outer := by
    rcases h with ⟨l,hl,hi,hj⟩ | ⟨_,rfl⟩
    · constructor
      · intro ei
        exact Classical.byContradiction fun nj =>
          hn i ei (.inr ⟨l,hl,hi,.inr ⟨j,hj,nj⟩⟩)
      · intro ej
        exact Classical.byContradiction fun ni =>
          hn j ej (.inr ⟨l,hl,hj,.inr ⟨i,hi,ni⟩⟩)
    · constructor
      · exact fun hi => Classical.byContradiction fun he => hn i hi (.inl he)
      · intro ht
        have h : i.twin.twin ∈ G.outer :=
          Classical.byContradiction fun he => hn i.twin ht (.inl he)
        simpa [Dart.twin] using h
  have reach (x y) (path : Relation.EqvGen G.DartStep x y) : x ∈ G.outer ↔ y ∈ G.outer := by
    induction path with
    | rel _ _ h => exact step _ _ h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have hd := hp.walks.mem_iff.mp (List.mem_flatten.mpr ⟨G.outer,by simp,start⟩)
  exact fun {x} hx => (reach d x (conn _ hd _ hx)).mp start

theorem bad_exists (p : PartialShape G) (conn : G.DartConnected) (nc : NonChain G) :
    ∃ i ∈ G.outer, Bad G i := by
  apply Classical.byContradiction
  intro no
  have hn (i) (hi : i ∈ G.outer) : ¬Bad G i := fun h => no ⟨i,hi,h⟩
  have start : p.right.start ∈ G.outer := by simp [p.cut,Side.darts]
  have sub := all_outer p.partition conn start hn
  rcases nc with h | ⟨l,hl,hdeg⟩
  · obtain ⟨f,_,he⟩ := List.exists_cons_of_ne_nil h
    have hf : f ∈ G.inner := by simp [he]
    have ne : f ≠ [] := by
      intro eq
      have fr := (p.internal f hf).2.1
      rw [eq] at fr
      change (0 : Int) = 4 at fr
      omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    have hm := List.mem_flatten.mpr ⟨f,hf,hx⟩
    have hp := p.partition.walks
    rw [List.flatten_cons] at hp
    have ho := sub (hp.mem_iff.mp (List.mem_append_right _ hm))
    have nd := hp.symm.nodup (Plane.darts_nodup _ p.partition.unique)
    exact (List.nodup_append.mp nd).2.2 x ho x hm rfl
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (List.length_pos_iff.mp (by omega))
    have ho := sub (p.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hx⟩))
    exact hn x ho (.inr ⟨l,hl,hx,.inl hdeg⟩)

end ConvexOrthogonal.Lens.Boundary

