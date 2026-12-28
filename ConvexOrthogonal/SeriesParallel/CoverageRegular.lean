import ConvexOrthogonal.SeriesParallel.SameCutRegular
import ConvexOrthogonal.SeriesParallel.RegionRegular
import ConvexOrthogonal.SeriesParallel.PlanWitness
import ConvexOrthogonal.SeriesParallel.Coverage

/-! §4.4. Every graph with a covered root cut has a connected rotation
system with Euler's count and simple faces. The only edge hypothesis
is that the root and all leaves have pairwise distinct edge labels. -/
namespace ConvexOrthogonal
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)} {l r : Side E}

theorem Series.Cut.euler (c : Series.Cut G H) :
    c.graph.vertices.length + c.graph.inner.length = c.graph.edges.length + 1 := by
  have ha := c.A.euler
  have hb := c.B.euler
  rw [c.A.split.length_eq,List.length_cons] at ha
  rw [c.B.split.length_eq,List.length_cons] at hb
  simp only [Series.Cut.graph,List.length_cons,List.length_append]
  omega

theorem Parallel.Cut.euler (c : Parallel.Cut G H) :
    c.graph.vertices.length + c.graph.inner.length = c.graph.edges.length + 1 := by
  have ha := c.A.U.euler
  have hb := c.B.U.euler
  rw [c.A.U.split.length_eq,List.length_cons,c.A.split.length_eq,List.length_cons] at ha
  rw [c.B.U.split.length_eq,List.length_cons,c.B.split.length_eq,List.length_cons] at hb
  simp only [Parallel.Cut.graph,List.length_cons,List.length_append]
  omega

theorem Plan.euler (t : Plan E u v) (h : t.region G l r) :
    G.vertices.length + G.inner.length = G.edges.length + 1 := by
  cases t with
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

namespace Plane.Removal
variable {P : Plane E → Prop} {d : Dart E} {t : Plan E u v}

/-- All incidence conditions follow from a marked cut and its plan.
This direction uses only the coverage by deletion. -/
theorem valid_of_cut (c : Removal G d) (same : SameCut c.graph H) (h : t.region H c.L c.R)
    (nd : (d.1 :: t.edges).Nodup) :
    G.Partitions ∧ G.FollowsRotation ∧ G.DartConnected ∧
    G.vertices.length + G.inner.length = G.edges.length + 1 ∧
    ∀ f ∈ G.outer :: G.inner, G.SimpleFace f := by
  obtain ⟨no,es⟩ := List.nodup_cons.mp nd
  obtain ⟨labels,rot⟩ := t.tracks _ _ _ h
  have hp := c.insert_partitions same.source
    (fun hx => no ((same.edges.trans labels).mem_iff.mp hx))
  exact ⟨hp,(c.rotation_iff hp).mpr (same.symm.follows rot),
    c.insert_connected same.source (same.symm.connected (t.connected _ _ _ h)),
    c.insert_euler (same.symm.euler (t.euler h)),
    (c.simple_faces_iff hp).mpr (same.symm.regular (t.regular es _ _ _ h))⟩

theorem CoversCuts.valid (cov : CoversCuts t.region P d) (nd : (d.1 :: t.edges).Nodup)
    (pg : P G) (c : Removal G d) :
    G.Partitions ∧ G.FollowsRotation ∧ G.DartConnected ∧
    G.vertices.length + G.inner.length = G.edges.length + 1 ∧
    ∀ f ∈ G.outer :: G.inner, G.SimpleFace f := by
  obtain ⟨_,same,h⟩ := cov.remove G pg c
  exact valid_of_cut c same h nd

end Plane.Removal
end ConvexOrthogonal
