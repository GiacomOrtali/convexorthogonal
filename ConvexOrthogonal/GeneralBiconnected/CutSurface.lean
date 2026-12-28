import ConvexOrthogonal.GeneralBiconnected.LensMirror
import ConvexOrthogonal.SeriesParallel.RemovalRotation
import ConvexOrthogonal.SeriesParallel.RemovalConnectivity

/-! §2 le:spqr. Properties needed to read the two orientations of a
rigid skeleton, once the reference edge has been cut out. -/
namespace ConvexOrthogonal.Plane
open Lens.Boundary Lens.Mirror
variable {E : Type} {G : Plane E} {d : Dart E}

structure CutSurface (G : Plane E) : Prop where
  part : G.Partitions
  order : G.FollowsRotation
  connected : G.DartConnected
  loopless : G.Loopless
  simple : ∀ l ∈ G.outer :: G.inner, G.SimpleFace l
  degree : ∀ v ∈ G.vertices, 2 ≤ v.length
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  lengths : ∀ l ∈ G.inner, 2 ≤ l.length

namespace CutSurface
variable (h : G.CutSurface)
include h

theorem once {l : List (Dart E)} (hl : l ∈ G.outer :: G.inner) {x : Dart E}
    (hx : x ∈ l) : x.twin ∉ l := by
  intro hi
  obtain ⟨y,hy,next⟩ := Route.next_exists hx
  obtain ⟨v,hv,n⟩ := h.order l hl x y next
  obtain ⟨a,b⟩ := next_mem n
  have eq := h.simple l hl v hv _ a _ b hi hy
  subst y
  have short := self_next (nodup h.part hv) n
  have deg := h.degree v hv
  simp [short] at deg

theorem mirror : (Lens.Mirror.graph G).CutSurface := by
  classical
  refine ⟨partitions h.part, follows h.order, Lens.Mirror.connected h.connected,
    ?_,?_,?_,?_,?_⟩
  · intro l hl x hx ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact h.loopless v hv x (List.mem_reverse.mp hx) (List.mem_reverse.mp ht)
  · intro l hl
    change l ∈ (G.outer :: G.inner).map walk at hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    exact simple_map h.part (h.simple u hu) (fun _ => mem_face h.part h.order hu)
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    simpa using h.degree v hv
  · simpa [Lens.Mirror.graph] using h.euler
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    simpa [walk] using h.lengths v hv

end CutSurface

namespace Removal
variable (r : G.Removal d)

theorem vertex_restriction (w) (hw : w ∈ r.graph.vertices) :
    ∃ v ∈ G.vertices, w ⊆ v ∧ v.length ≤ w.length + 1 := by
  have pole {s : List (Dart E)} {y : Dart E} (h : After s y w) :
      w ⊆ s ∧ s.length ≤ w.length + 1 :=
    ⟨fun _ i => h.perm.mem_iff.mpr (List.mem_cons_of_mem _ i),h.perm.length_eq.le⟩
  rcases List.mem_cons.mp hw with a|b
  · subst w
    exact ⟨_,r.vs.mem_iff.mpr List.mem_cons_self,pole r.atU⟩
  rcases List.mem_cons.mp b with a|b
  · subst w
    exact ⟨_,r.vs.mem_iff.mpr (by simp),pole r.atV⟩
  exact ⟨w,r.vs.mem_iff.mpr (by simp [b]),fun _ x => x,by omega⟩

theorem cut_surface (h : G.CutSurface) (degree : ∀ v ∈ G.vertices, 3 ≤ v.length)
    (outer : r.graph.SimpleFace r.graph.outer) : r.graph.CutSurface := by
  refine ⟨r.partitions h.part,(r.rotation_iff h.part).mp h.order,
    (r.connected_iff h.part h.order).mp h.connected,?_,?_,?_,r.euler h.euler,?_⟩
  · intro v hv x hx ht
    obtain ⟨w,hw,sub,_⟩ := r.vertex_restriction v hv
    exact h.loopless w hw x (sub hx) (sub ht)
  · intro l hl
    rcases List.mem_cons.mp hl with a|a
    · exact a.symm ▸ outer
    have mem := r.fs.mem_iff.mpr (List.mem_cons_of_mem _ a)
    intro v hv x hx y hy i j
    obtain ⟨w,hw,sub,_⟩ := r.vertex_restriction v hv
    exact h.simple l (List.mem_cons_of_mem _ mem) w hw x (sub hx) y (sub hy) i j
  · intro v hv
    obtain ⟨w,hw,_,len⟩ := r.vertex_restriction v hv
    exact Nat.le_of_succ_le_succ ((degree w hw).trans len)
  · exact fun l hl => h.lengths l (r.fs.mem_iff.mpr (List.mem_cons_of_mem _ hl))

end Removal
end ConvexOrthogonal.Plane
