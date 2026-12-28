import ConvexOrthogonal.PlaneGraphs.OuterAlignment
import ConvexOrthogonal.PlaneGraphs.OuterSolver

/-!
# §3.4, co:14. Choosing the corresponding outer walk

We require uniqueness of the rotation system up to reflection and edge
labels, as supplied by Whitney for simple triconnected graphs. For a
multigraph the same hypothesis includes alignment of the parallel copies.
No face correspondence or feasibility transfer is an input.
-/
namespace ConvexOrthogonal.Plane.Outer
variable {E : Type} [DecidableEq E] {G H : Plane E}

namespace Labels
variable {r : Labels E}

private theorem dart_image (h : r.Aligned G H) (d : Dart E) (hd : d ∈ darts G.edges) :
    (r.rename H).dart d ∈ darts H.edges := by
  rw [mem_darts,h.edges.mem_iff.symm]
  exact List.mem_map.mpr ⟨d.1,(mem_darts _ _).mp hd,rfl⟩

private theorem dart_preimage (h : r.Aligned G H) (d : Dart E) (hd : d ∈ darts H.edges) :
    ∃ x ∈ darts G.edges, (r.rename H).dart x = d := by
  rcases d with ⟨e,b⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.edges.mem_iff.mpr ((mem_darts _ _).mp hd))
  refine ⟨(x,b ^^ (r.rename H).direction x),(mem_darts _ _).mpr hx, ?_⟩
  simp [Renaming.dart, rename]

private theorem walk_members {l v} (h : (r.rename H).Walk l v) (d : Dart E) :
    d ∈ l ↔ (r.rename H).dart d ∈ v := by
  obtain ⟨a,b,ha,hb⟩ := h
  have perm : ((items l).map (r.rename H).item).Perm (items v) := by
    rw [ha]
    apply List.perm_append_comm.trans
    rw [← hb]
    unfold order
    split
    · exact List.reverse_perm _
    · exact .refl _
  have mem := perm.mem_iff (a := (r.rename H).item (.inr d))
  rw [List.mem_map_of_injective (r.item_injective H)] at mem
  change (.inr d ∈ items l) ↔ (.inr ((r.rename H).dart d) ∈ items v) at mem
  simpa [items] using mem

/-- Select the preimage of one dart of the requested outer walk. It
determines the outer trial. All the remaining walks go to internal faces. -/
theorem Aligned.select (h : r.Aligned G H) (pg : G.Partitions) (ph : H.Partitions)
    (fg : G.FollowsRotation) (fh : H.FollowsRotation)
    (ng : ∀ l ∈ G.outer :: G.inner, l ≠ []) (nh : H.outer ≠ []) :
    ∃ l ∈ G.outer :: G.inner, (r.rename H).Matches (G.atFace l) H := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ nh
  have hm := ph.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨H.outer,List.mem_cons_self,hd⟩)
  obtain ⟨x,hx,rfl⟩ := dart_preimage h d hm
  obtain ⟨l,hl,hxl⟩ := List.mem_flatten.mp (pg.walks.mem_iff.mpr hx)
  have out := h.walk pg ph fg fh hl List.mem_cons_self hxl hd
  refine ⟨l,hl,h.edges,fun _ hv => h.vertex ph hv, ?_⟩
  intro q hq
  simp only [Plane.faces,List.mem_cons,List.mem_map] at hq
  rcases hq with rfl | ⟨u,hu,rfl⟩
  · exact ⟨H.outer,List.mem_cons_self,out⟩
  · have hm : u ∈ G.outer :: G.inner :=
      (List.perm_cons_erase hl).mem_iff.mpr (List.mem_cons_of_mem _ hu)
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (ng _ hm)
    have hdy := pg.walks.mem_iff.mp (List.mem_flatten.mpr ⟨u,hm,hy⟩)
    obtain ⟨v,hv,hyv⟩ := List.mem_flatten.mp
      (ph.walks.mem_iff.mpr (dart_image h y hdy))
    have vn : v ∈ H.inner := by
      rcases List.mem_cons.mp hv with rfl | hi
      · have outside := (walk_members out y).mpr hyv
        have part := pg.atFace hl
        have nd := part.walks.nodup_iff.mpr part.darts_nodup
        rw [List.flatten_cons,List.nodup_append] at nd
        exact False.elim (nd.2.2 y outside y (List.mem_flatten.mpr ⟨u,hu,hy⟩) rfl)
      · exact hi
    exact ⟨v,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,vn,rfl⟩), h.walk pg ph fg fh hm hv hy hyv⟩

end Labels

/-- The family contains the trials and consists of embeddings of the same
rotation system up to a global reflection and edge names. This is purely an
input on local vertex rotations and dart partitions. -/
structure UniqueRotations (G : Plane E) (family : Plane E → Prop) : Prop where
  trials : ∀ l ∈ G.outer :: G.inner, family (G.atFace l)
  valid : ∀ H, family H → H.Partitions ∧ H.FollowsRotation ∧ H.outer ≠ []
  unique : ∀ H, family H → ∃ r : Labels E, r.Aligned G H

theorem UniqueRotations.coverage {family} (h : UniqueRotations G family)
    (pg : G.Partitions) (fg : G.FollowsRotation) (ng : ∀ l ∈ G.outer :: G.inner, l ≠ []) :
    RotationCoverage G family := by
  refine ⟨h.trials,?_⟩
  intro H hh
  obtain ⟨ph,fh,nh⟩ := h.valid H hh
  obtain ⟨r,hr⟩ := h.unique H hh
  obtain ⟨l,hl,hm⟩ := hr.select pg ph fg fh ng nh
  exact ⟨l,hl,_,hm⟩

/-- Triconnected specialization of co:14, conditional on uniqueness of the
local rotations. All planar embeddings, including their outer faces, are
compared with the result of the augmented solver scan. -/
theorem co_14_unique_rotations {family} (hu : UniqueRotations G family)
    (pg : G.Partitions) (fg : G.FollowsRotation) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) (ng : ∀ l ∈ G.outer :: G.inner, l ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {solve} (run : AugmentedSolver G solve) :
    Answers (fun x : Plane E × Shape E => family x.1 ∧ x.1.Convex x.2)
      (fun x => (x.1.cost x.2 : Int)) (exportChoice G solve) :=
  co_14_all_embeddings pg deg sep (run.spec pg ng euler) (hu.coverage pg fg ng)

end ConvexOrthogonal.Plane.Outer
