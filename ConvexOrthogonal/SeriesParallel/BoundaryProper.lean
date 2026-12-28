import ConvexOrthogonal.SeriesParallel.EmbeddingInput

/-! §4.1 le:boundary-faces. If each child face remained in one
simple face of the full graph, the child darts at a pole would be
closed under the full rotation. This is impossible at a proper pole. -/
namespace ConvexOrthogonal
namespace Route
variable {α : Type} {x : α} {l b : List α}

theorem close_next (p : α → Prop) (h : ∀ i j, CyclicNext l i j → p i → p j)
    (hx : x ∈ l) (px : p x) : ∀ y ∈ l, p y := by
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp hx
  have move : Along (fun i j => p i → p j) ((x :: c) ++ a) :=
    fun i j he => h i j (along_rotate _ _ i j he)
  have run (t : List α) (z : α) (good : Along (fun i j => p i → p j) (z :: t))
      (first : p z) : ∀ y ∈ z :: t, p y := by
    induction t generalizing z with
    | nil => simpa
    | cons w t ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact first
      exact ih w good.tail (good.first first) y m
  intro y hy
  exact run (c ++ a) x move px y (List.perm_append_comm.mem_iff.mp hy)

end Route
namespace Plane
variable {E : Type} {G H B : Plane E} {a b : List (Dart E)}

private theorem advance {x : Dart E}
    (h : H.Partitions) (f : H.FollowsRotation)
    (g : G.Embeds B)
    (faces : ∀ l ∈ H.outer :: H.inner, ∃ t ∈ B.outer :: B.inner, l ⊆ t)
    (ha : a ∈ H.vertices) (hb : b ∈ B.vertices) (sub : a ⊆ b) (hx : x ∈ a) :
    ∃ y ∈ a, CyclicNext b x y := by
  have mem := h.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,ha,hx⟩)
  have other : x.twin ∈ darts H.edges := (mem_darts _ _).mpr ((mem_darts x _).mp mem)
  obtain ⟨l,m,i⟩ := List.mem_flatten.mp (h.walks.mem_iff.mpr other)
  obtain ⟨t,mt,lt⟩ := faces l m
  obtain ⟨y,hy,step⟩ := Route.next_exists i
  obtain ⟨z,hz,next⟩ := Route.next_exists (lt i)
  obtain ⟨v,hv,turn⟩ := f l m _ _ step
  obtain ⟨w,hw,turn'⟩ := g.rot t mt _ _ next
  rw [show x.twin.twin = x by simp [Dart.twin]] at turn turn'
  obtain ⟨r,hr,tr⟩ := Route.next_exists hx
  obtain ⟨s,hs,ts⟩ := Route.next_exists (sub hx)
  obtain rfl := Route.across_blocks (h.vertices.symm.nodup (darts_nodup _ h.unique))
    hv ha turn tr
  obtain rfl := Route.across_blocks (g.part.vertices.symm.nodup (darts_nodup _ g.part.unique))
    hw hb turn' ts
  obtain rfl := g.faces _ mt _ hb _ (sub hr) _ hs (lt hy) hz
  exact ⟨_,hr,ts⟩

theorem no_face_inclusion (h : H.Partitions) (f : H.FollowsRotation)
    (g : G.Embeds B) (ha : a ∈ H.vertices) (hb : b ∈ B.vertices)
    (sub : a ⊆ b) (ne : a ≠ []) (lt : a.length < b.length) :
    ¬∀ l ∈ H.outer :: H.inner, ∃ t ∈ B.outer :: B.inner, l ⊆ t := by
  intro faces
  have flat := g.part.vertices.symm.nodup (darts_nodup _ g.part.unique)
  obtain ⟨p,q,e⟩ := List.mem_iff_append.mp hb
  rw [e,List.flatten_append,List.flatten_cons] at flat
  have nd := (List.nodup_append.mp (List.nodup_append.mp flat).2.1).1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have closed (i j) (m : CyclicNext b i j) (hi : i ∈ a) : j ∈ a := by
    obtain ⟨k,hk,h⟩ := advance h f g faces ha hb sub hi
    rwa [Route.next_unique nd m h]
  have rev : b ⊆ a := fun y hy => Route.close_next (· ∈ a) closed (sub hx) hx y hy
  exact (Nat.not_le_of_lt lt) (nd.length_le_of_subset rev)

private theorem unique_vertex {x : Dart E} (p : G.Partitions)
    (ma : a ∈ G.vertices) (mb : b ∈ G.vertices) (i : x ∈ a) (j : x ∈ b) : a = b := by
  have nd := p.vertices.symm.nodup (darts_nodup _ p.unique)
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp ma
  rw [e,List.flatten_append,List.flatten_cons,List.nodup_append,List.nodup_append] at nd
  rw [e] at mb
  rcases List.mem_append.mp mb with h | h
  · exact (nd.2.2 _ (List.mem_flatten.mpr ⟨_,h,j⟩) _ (List.mem_append_left _ i) rfl).elim
  rcases List.mem_cons.mp h with rfl | m
  · rfl
  exact (nd.2.1.2.2 _ i _ (List.mem_flatten.mpr ⟨_,m,j⟩) rfl).elim

theorem distinct_at_pole {u : PoleSpec (Dart E)} {L R : Side E}
    (gp : G.Partitions) (g : G.Embeds B) (spec : u.OnGraph G)
    (h : H.Partitions) (f : H.FollowsRotation) (cut : H.outer = R.darts ++ L.darts)
    (pole : PartialShape.AtPole H R.start u)
    (inner : ∀ l ∈ H.inner, ∃ t ∈ B.outer :: B.inner, l ⊆ t)
    {l r : List (Dart E)} (ml : l ∈ B.outer :: B.inner) (mr : r ∈ B.outer :: B.inner)
    (hl : L.darts ⊆ l) (hr : R.darts ⊆ r) : l ≠ r := by
  rintro rfl
  obtain ⟨_,⟨head,x,y,m,rfl⟩,perm⟩ := pole
  obtain ⟨v,hv,pv⟩ := spec
  have p : (x ++ y).Perm u.inside := List.perm_append_comm.trans perm
  have mem : R.start ∈ x ++ y := List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? head)
  have sub : x ++ y ⊆ v :=
    fun _ e => pv.mem_iff.mp (List.mem_append_left _ (p.mem_iff.mp e))
  have edge := gp.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hv,sub mem⟩)
  have i : R.start ∈ darts B.edges :=
    (mem_darts _ _).mpr (g.edges.mem_iff.mpr ((mem_darts _ _).mp edge))
  obtain ⟨w,hw,iw⟩ := List.mem_flatten.mp (g.part.vertices.mem_iff.mpr i)
  obtain ⟨t,mt,pt⟩ := g.same w hw
  obtain rfl := unique_vertex gp hv mt (sub mem) (pt.mem_iff.mp iw)
  have lt : (x ++ y).length < w.length := by
    rw [p.length_eq,pt.length_eq,← pv.length_eq,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr u.outside_ne)
  apply no_face_inclusion h f g m hw (fun _ z => pt.mem_iff.mpr (sub z))
    (List.ne_nil_of_mem mem) lt
  intro l' m'
  rcases List.mem_cons.mp m' with rfl | m'
  · refine ⟨_,ml,?_⟩
    rw [cut]
    exact List.append_subset.mpr ⟨hr,hl⟩
  exact inner _ m'

end Plane
end ConvexOrthogonal
