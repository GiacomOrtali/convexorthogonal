import ConvexOrthogonal.SeriesParallel.CoverageRegular
import ConvexOrthogonal.SeriesParallel.SimpleSeparation

/-! §4.4. Incidence assumptions for a family obtained by closing plans.
The witness required here is one marked decomposition of each member.
It does not assert coverage at every root, or existence of a shape. -/
namespace ConvexOrthogonal
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)} {l r : Side E}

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

theorem Plan.inner_length (t : Plan E u v) (h : t.region G l r) :
    ∀ f ∈ G.inner, 2 ≤ f.length := by
  induction t generalizing G l r with
  | edge =>
    obtain ⟨eq,_,_⟩ := h
    subst G
    simp [Q.graph]
  | series _ _ _ a b =>
    obtain ⟨_,_,c,h,k,_,rfl,_⟩ := h
    exact fun f hf => (List.mem_append.mp hf).elim (a h f) (b k f)
  | both _ _ _ a b =>
    rcases h with ⟨_,_,c,h,k,_,rfl,_⟩ | ⟨_,_,c,h,k,_,rfl,_⟩
    · exact parallel_length c (a h) (b k)
    · exact parallel_length c (b h) (a k)
  | six _ _ _ _ a b i =>
    rcases h with ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩ |
      ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩ |
      ⟨_,_,_,c,h,k,z,_,rfl,_⟩ | ⟨_,_,_,c,h,k,z,_,rfl,_⟩
    · exact triple_length c (a h) (b k) (i z)
    · exact triple_length c (a h) (i k) (b z)
    · exact triple_length c (b h) (a k) (i z)
    · exact triple_length c (b h) (i k) (a z)
    · exact triple_length c (i h) (a k) (b z)
    · exact triple_length c (i h) (b k) (a z)

namespace Plane.Removal
variable {P : Plane E → Prop} {d : Dart E} {t : Plan E u v}

theorem face_length (c : Removal G d) (same : SameCut c.graph H) (h : t.region H c.L c.R) :
    ∀ f ∈ G.outer :: G.inner, 2 ≤ f.length := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [c.outerCut.perm.length_eq]
    simp [Side.darts]
  rcases List.mem_cons.mp (c.fs.mem_iff.mp hf) with rfl | hf
  · rw [c.innerCut.perm.length_eq]
    simp [Side.darts]
  · obtain ⟨g,hg,e⟩ := same.inner.toRight _ hf
    rw [e.perm.length_eq]
    exact t.inner_length h _ hg

/-- At least one real root gives a plan with the prescribed edge labels. -/
def HasPlan (H G : Plane E) : Prop :=
  ∃ (d : Dart E) (u v : PoleSpec (Dart E)) (t : Plan E u v) (c : Removal G d) (K : Plane E),
    (d.1 :: t.edges).Perm H.edges ∧ SameCut c.graph K ∧ t.region K c.L c.R

theorem CoversCuts.hasPlan (cov : CoversCuts t.region P d) (pg : P G) (c : Removal G d)
    (labels : (d.1 :: t.edges).Perm H.edges) : HasPlan H G := by
  obtain ⟨K,same,h⟩ := cov.remove G pg c
  exact ⟨d,_,_,t,c,K,labels,same,h⟩

theorem HasPlan.valid (h : HasPlan H G) (part : H.Partitions) :
    G.edges.Perm H.edges ∧ G.Partitions ∧ G.FollowsRotation ∧ G.Loopless ∧
    G.DartConnected ∧ G.vertices.length + G.inner.length = G.edges.length + 1 ∧
    ∀ f ∈ G.outer :: G.inner, G.SimpleFace f := by
  obtain ⟨d,u,v,t,c,K,labels,same,h⟩ := h
  obtain ⟨hp,hf,hc,he,hs⟩ := valid_of_cut c same h (labels.symm.nodup part.unique)
  have cut := same.edges.trans (t.tracks _ _ _ h).1
  exact ⟨c.es.trans ((List.Perm.cons _ cut).trans labels),hp,hf,
    loopless_of_faces hp hf hs (face_length c same h),hc,he,hs⟩

theorem Family.of_covered (part : H.Partitions) (deg : ∀ v ∈ H.vertices, 2 ≤ v.length)
    (same : ∀ G, P G → SameVertices H G) (cover : ∀ G, P G → HasPlan H G) :
    Family H P := by
  have valid := fun G h => (cover G h).valid part
  refine ⟨part,deg,same,fun G h => (valid G h).1,fun G h => (valid G h).2.1,
    fun G h => (valid G h).2.2.1,fun G h => (valid G h).2.2.2.1,?_,
    fun G h => (valid G h).2.2.2.2.2.1⟩
  intro G h
  obtain ⟨_,hp,hf,_,_,_,hs⟩ := valid G h
  apply separate_outer hp hf (hs _ List.mem_cons_self)
  intro w hw
  obtain ⟨v,hv,perm⟩ := same G h w hw
  rw [perm.length_eq]
  exact deg v hv

end Plane.Removal
end ConvexOrthogonal
