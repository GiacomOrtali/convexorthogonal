import ConvexOrthogonal.GeneralBiconnected.MixedLocal
import ConvexOrthogonal.SeriesParallel.SPRotations

/-! §5.6. S and P preserve the topological data of their children.
The arguments only use the rotation cuts and the sets of edge labels. -/
namespace ConvexOrthogonal.SPQR.Gate
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {G H : Plane E} {l r : Side E}

private theorem side_length (x y : Side E) : 2 ≤ (x.darts ++ y.darts).length := by
  simp only [Side.darts,List.length_append,List.length_cons]
  omega

private theorem parallel_length (c : Parallel.Cut G H)
    (ha : ∀ f ∈ G.inner, 2 ≤ f.length) (hb : ∀ f ∈ H.inner, 2 ≤ f.length) :
    ∀ f ∈ c.graph.inner, 2 ≤ f.length := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact side_length _ _
  · exact (List.mem_append.mp hf).elim (ha f) (hb f)

private theorem triple_length {I : Plane E} (c : Triple.Cut G H I)
    (ha : ∀ f ∈ G.inner, 2 ≤ f.length) (hb : ∀ f ∈ H.inner, 2 ≤ f.length)
    (hi : ∀ f ∈ I.inner, 2 ≤ f.length) :
    ∀ f ∈ c.graph.inner, 2 ≤ f.length :=
  parallel_length c.second (parallel_length c.first ha hb) hi

theorem lengths (g : Gate D L d u v)
    (ih : ∀ i : Wire D, d.Child i.1 → ∀ K m n, F i K m n → ∀ f ∈ K.inner, 2 ≤ f.length)
    (h : g.region F G l r) :
    ∀ f ∈ G.inner, 2 ≤ f.length := by
  cases g with
  | edge =>
    obtain ⟨eq,_,_⟩ := h
    subst G
    simp [Q.graph]
  | series _ p _ =>
    obtain ⟨_,_,c,h,k,_,rfl,_⟩ := h
    exact fun f hf => (List.mem_append.mp hf).elim (ih _ p.cx _ _ _ h f) (ih _ p.cy _ _ _ k f)
  | both _ p _ =>
    have a := @ih p.x p.cx
    have b := @ih p.y p.cy
    rcases h with ⟨_,_,c,h,k,_,rfl,_⟩ | ⟨_,_,c,h,k,_,rfl,_⟩
    · exact parallel_length c (a _ _ _ h) (b _ _ _ k)
    · exact parallel_length c (b _ _ _ h) (a _ _ _ k)
  | six _ p _ =>
    have a := @ih p.x p.cx
    have b := @ih p.y p.cy
    have i := @ih p.z p.cz
    rcases h with ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩ |
      ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩ |
      ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩
    · exact triple_length c (a _ _ _ h) (b _ _ _ k) (i _ _ _ z)
    · exact triple_length c (a _ _ _ h) (i _ _ _ k) (b _ _ _ z)
    · exact triple_length c (b _ _ _ h) (a _ _ _ k) (i _ _ _ z)
    · exact triple_length c (b _ _ _ h) (i _ _ _ k) (a _ _ _ z)
    · exact triple_length c (i _ _ _ h) (a _ _ _ k) (b _ _ _ z)
    · exact triple_length c (i _ _ _ h) (b _ _ _ k) (a _ _ _ z)

theorem outer (g : Gate D L d u v) (h : g.region F G l r) :
    G.outer = r.darts ++ l.darts := by
  cases g with
  | edge => obtain ⟨rfl,rfl,rfl⟩ := h; rfl
  | series => obtain ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ := h; rfl
  | both =>
    rcases h with ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,rfl,_,rfl,rfl⟩ <;> rfl
  | six =>
    rcases h with ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ |
      ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ |
      ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl,_,rfl,rfl⟩ <;> rfl

theorem partitions (g : Gate D L d u v) (he : G.edges.Nodup) (h : g.region F G l r) :
    G.Partitions := by
  cases g with
  | edge d => obtain ⟨rfl,_,_⟩ := h; exact Q.partitions d
  | series => obtain ⟨_,_,c,_,_,_,rfl,_⟩ := h; exact c.partitions he
  | both =>
    rcases h with ⟨_,_,c,_,_,_,rfl,_⟩ | ⟨_,_,c,_,_,_,rfl,_⟩ <;> exact c.partitions he
  | six =>
    rcases h with ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ <;> exact c.second.partitions he

theorem euler (g : Gate D L d u v) (h : g.region F G l r) :
    G.vertices.length + G.inner.length = G.edges.length + 1 := by
  cases g with
  | edge =>
    obtain ⟨eq,_,_⟩ := h
    subst G
    rfl
  | series =>
    obtain ⟨_,_,c,_,_,_,rfl,_⟩ := h
    exact c.euler
  | both =>
    rcases h with ⟨_,_,c,_,_,_,rfl,_⟩ | ⟨_,_,c,_,_,_,rfl,_⟩ <;> exact c.euler
  | six =>
    rcases h with ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ |
      ⟨_,_,_,c,_,_,_,_,rfl,_⟩ | ⟨_,_,_,c,_,_,_,_,rfl,_⟩ <;> exact c.second.euler

end ConvexOrthogonal.SPQR.Gate
