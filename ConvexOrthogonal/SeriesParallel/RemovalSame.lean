import ConvexOrthogonal.SeriesParallel.SameCutRotation
import ConvexOrthogonal.SeriesParallel.RemovalRotation

/-! §§4.4–4.5. Deleting the same oriented real edge from two
representatives of one vertex rotation system produces the same marked
cut. The starting positions of the original rows can be arbitrary. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} {G H : Plane E} {d : Dart E} {v w s t : List (Dart E)}

theorem After.rotated (h : After v d s) : v.IsRotated (d :: s) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  change (a ++ d :: b).IsRotated ((d :: b) ++ a)
  exact List.isRotated_append

private theorem row_eq (hp : G.Partitions) (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
    (dx : d ∈ v) (dy : d ∈ w) : v = w := by
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hv
  have nd := hp.vertices.symm.nodup (darts_nodup _ hp.unique)
  rw [e] at nd hw
  have hs := List.perm_middle.flatten.nodup nd
  rw [List.flatten_cons,List.nodup_append] at hs
  rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hw) with rfl | ho
  · rfl
  · exact (hs.2.2 _ dx _ (List.mem_flatten.mpr ⟨_,ho,dy⟩) rfl).elim

theorem After.same (hp : G.Partitions) (hq : H.Partitions)
    (rot : SameRows G.vertices H.vertices) (hv : v ∈ G.vertices) (hw : w ∈ H.vertices)
    (a : After v d s) (b : After w d t) : s = t := by
  obtain ⟨u,hu,eq⟩ := rot.toRight _ hv
  obtain rfl := row_eq hq hu hw (eq.mem_iff.mp a.mem) b.mem
  have nd := hp.vertices.symm.nodup (darts_nodup _ hp.unique)
  obtain ⟨i,j,e⟩ := List.mem_iff_append.mp hv
  rw [e,List.flatten_append,List.flatten_cons] at nd
  have nd' := a.perm.nodup (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  exact (List.cons.inj (SameCut.same_start nd' (a.rotated.symm.trans (eq.trans b.rotated)) rfl)).2

namespace Removal
variable (r : Removal G d) (q : Removal H d)

private theorem match_vertices (hp : G.Partitions)
    (rot : SameRows G.vertices H.vertices) :
    ∀ x ∈ r.vertices, ∃ y ∈ q.vertices, x.IsRotated y := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := rot.toRight x (r.vs.mem_iff.mpr (by simp [hx]))
  have no (i) (hi : i ∈ y) : i.1 ≠ d.1 :=
    r.vertex_dart_ne hp (List.mem_flatten.mpr ⟨x,by simp [graph,hx],eq.mem_iff.mpr hi⟩)
  rcases List.mem_cons.mp (q.vs.mem_iff.mp hy) with rfl | hy
  · exact (no _ q.atU.mem rfl).elim
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (no _ q.atV.mem rfl).elim
  exact ⟨y,hy,eq⟩

private theorem pole_rows (hp : G.Partitions) (hq : H.Partitions)
    (rot : SameRows G.vertices H.vertices) :
    (r.R.start :: r.ur) = (q.R.start :: q.ur) ∧ (r.L.start :: r.vr) = (q.L.start :: q.vr) :=
  ⟨After.same hp hq rot (r.vs.mem_iff.mpr List.mem_cons_self)
      (q.vs.mem_iff.mpr List.mem_cons_self) r.atU q.atU,
    After.same hp hq rot (r.vs.mem_iff.mpr (by simp)) (q.vs.mem_iff.mpr (by simp)) r.atV q.atV⟩

theorem same_rows (hp : G.Partitions) (hq : H.Partitions)
    (rot : SameRows G.vertices H.vertices) : SameRows r.graph.vertices q.graph.vertices := by
  obtain ⟨u,v⟩ := r.pole_rows q hp hq rot
  refine ⟨?_,?_,?_⟩
  · have eq := rot.length
    rw [r.vs.length_eq,q.vs.length_eq] at eq
    exact eq
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · exact ⟨_,List.mem_cons_self,by rw [u]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by rw [v]⟩
    obtain ⟨k,hk,h'⟩ := r.match_vertices q hp rot _ h
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk),h'⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · exact ⟨_,List.mem_cons_self,by rw [u]⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by rw [v]⟩
    obtain ⟨k,hk,h'⟩ := q.match_vertices r hq rot.symm _ h
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk),h'.symm⟩

theorem same_cut (hp : G.Partitions) (hq : H.Partitions)
    (hf : G.FollowsRotation) (hk : H.FollowsRotation)
    (he : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hj : H.vertices.length + H.inner.length = H.edges.length + 1)
    (rot : SameRows G.vertices H.vertices)
    (gn : ∀ f ∈ G.inner, f ≠ []) (hn : ∀ f ∈ H.inner, f ≠ []) :
    SameCut r.graph q.graph ∧ r.L = q.L ∧ r.R = q.R := by
  obtain ⟨u,v⟩ := r.pole_rows q hp hq rot
  exact SameCut.of_rotations (r.partitions hp) (q.partitions hq)
    ((r.rotation_iff hp).mp hf) ((q.rotation_iff hq).mp hk)
    (r.euler he) (q.euler hj) (r.same_rows q hp hq rot)
    (fun f h => gn f (r.fs.mem_iff.mpr (List.mem_cons_of_mem _ h)))
    (fun f h => hn f (q.fs.mem_iff.mpr (List.mem_cons_of_mem _ h)))
    rfl rfl (List.cons.inj v).1 (List.cons.inj u).1

end Removal
end ConvexOrthogonal.Plane

namespace ConvexOrthogonal
variable {A E : Type} {x y z : List (List A)} {G H K : Plane E}

theorem SameRows.refl (x : List (List A)) : SameRows x x :=
  ⟨rfl,fun _ h => ⟨_,h,.refl _⟩,fun _ h => ⟨_,h,.refl _⟩⟩

theorem SameRows.trans (a : SameRows x y) (b : SameRows y z) : SameRows x z := by
  refine ⟨a.length.trans b.length,?_,?_⟩
  · intro l hl
    obtain ⟨m,hm,eq⟩ := a.toRight _ hl
    obtain ⟨n,hn,eq'⟩ := b.toRight _ hm
    exact ⟨n,hn,eq.trans eq'⟩
  · intro l hl
    obtain ⟨m,hm,eq⟩ := b.toLeft _ hl
    obtain ⟨n,hn,eq'⟩ := a.toLeft _ hm
    exact ⟨n,hn,eq'.trans eq⟩

theorem SameCut.refl (hp : G.Partitions) : SameCut G G :=
  ⟨hp,hp,.refl _,.refl _,.refl _,rfl⟩

theorem SameCut.trans (a : SameCut G H) (b : SameCut H K) : SameCut G K :=
  ⟨a.source,b.target,a.edges.trans b.edges,a.vertices.trans b.vertices,
    a.inner.trans b.inner,a.outer.trans b.outer⟩

end ConvexOrthogonal
