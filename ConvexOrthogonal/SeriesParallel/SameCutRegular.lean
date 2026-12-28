import ConvexOrthogonal.SeriesParallel.RemovalRegular
import ConvexOrthogonal.SeriesParallel.SameCut

/-! §4.4. The rotation rule, connectivity, Euler's count and the
regularity of the marked boundary are independent of the order of the
rows and of their cyclic representatives. -/
namespace ConvexOrthogonal
variable {E : Type} {G H : Plane E} {l r : Side E}

namespace SameCut
variable (h : SameCut G H)
include h

theorem follows (hf : G.FollowsRotation) : H.FollowsRotation := by
  intro w hw x y step
  have old : G.Successor x y := by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hf _ List.mem_cons_self _ _ (by rwa [h.outer])
    obtain ⟨v,hv,eq⟩ := h.inner.toLeft _ hw
    obtain ⟨a,b,rfl,rfl⟩ := Plane.Outer.split_rotation eq
    exact hf _ (List.mem_cons_of_mem _ hv) _ _ step.rotate
  obtain ⟨v,hv,k⟩ := old
  obtain ⟨z,hz,eq⟩ := h.vertices.toRight _ hv
  obtain ⟨a,b,rfl,rfl⟩ := Plane.Outer.split_rotation eq
  exact ⟨_,hz,k.rotate⟩

theorem connected (hc : G.DartConnected) : H.DartConnected := by
  have mem (x) (hx : x ∈ Plane.darts H.edges) : x ∈ Plane.darts G.edges :=
    (Plane.mem_darts _ _).mpr (h.edges.mem_iff.mpr ((Plane.mem_darts _ _).mp hx))
  have lift {x y} (p : Relation.EqvGen G.DartStep x y) : Relation.EqvGen H.DartStep x y := by
    induction p with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
    | rel _ _ step =>
      apply Relation.EqvGen.rel
      rcases step with ⟨v,hv,a,b⟩ | ⟨he,k⟩
      · obtain ⟨w,hw,eq⟩ := h.vertices.toRight _ hv
        exact .inl ⟨_,hw,eq.mem_iff.mp a,eq.mem_iff.mp b⟩
      · exact .inr ⟨h.edges.mem_iff.mp he,k⟩
  exact fun x hx y hy => lift (hc x (mem x hx) y (mem y hy))

theorem regular (hr : G.RegularBoundary l r) : H.RegularBoundary l r := by
  have keep {w : List (Dart E)} (hw : G.SimpleFace w) : H.SimpleFace w := by
    intro v hv x hx y hy
    obtain ⟨t,ht,eq⟩ := h.vertices.toLeft _ hv
    exact hw _ ht _ (eq.mem_iff.mpr hx) _ (eq.mem_iff.mpr hy)
  refine ⟨?_,keep hr.left,keep hr.right⟩
  intro w hw
  obtain ⟨t,ht,eq⟩ := h.inner.toLeft _ hw
  exact (keep (hr.inner _ ht)).subset (fun _ hx => eq.mem_iff.mpr hx)

theorem euler (he : G.vertices.length + G.inner.length = G.edges.length + 1) :
    H.vertices.length + H.inner.length = H.edges.length + 1 := by
  rwa [← h.vertices.length,← h.inner.length,← h.edges.length_eq]

end SameCut

namespace Plane.Removal
variable {d : Dart E} (r : Removal G d)

private theorem extract {a b s t : List (Dart E)} {ls zs : List (List (Dart E))}
    {x y : Dart E} (hl : ls.Perm (a :: b :: zs))
    (ha : After a x s) (hb : After b y t) :
    ls.flatten.Perm (x :: y :: (s ++ t ++ zs.flatten)) := by
  apply hl.flatten.trans
  rw [List.flatten_cons,List.flatten_cons,List.append_assoc]
  apply (ha.perm.append (hb.perm.append (.refl _))).trans
  exact List.Perm.cons _ List.perm_middle

theorem insert_partitions (hp : r.graph.Partitions) (hn : d.1 ∉ r.edges) : G.Partitions := by
  have hw := extract (List.Perm.cons G.outer r.fs) r.outerCut r.innerCut
  have hv := extract r.vs r.atU r.atV
  have he : (darts G.edges).Perm (darts (d.1 :: r.edges)) :=
    (r.es.map (fun e => [(e,false),(e,true)])).flatten
  have hd : (darts (d.1 :: r.edges)).Perm (d :: d.twin :: darts r.edges) := by
    obtain ⟨e,b⟩ := d
    cases b
    · exact .refl _
    · exact .swap _ _ _
  refine ⟨r.es.symm.nodup (List.nodup_cons.mpr ⟨hn,hp.unique⟩),?_,?_⟩
  · rw [List.append_assoc] at hv
    exact hv.trans ((List.Perm.cons _ (List.Perm.cons _ hp.vertices)).trans
      ((List.Perm.swap _ _ _).trans (he.trans hd).symm))
  · exact hw.trans ((List.Perm.cons _ (List.Perm.cons _ hp.walks)).trans (he.trans hd).symm)

theorem insert_euler
    (he : r.graph.vertices.length + r.graph.inner.length = r.graph.edges.length + 1) :
    G.vertices.length + G.inner.length = G.edges.length + 1 := by
  rw [r.vs.length_eq,r.fs.length_eq,r.es.length_eq]
  simp [graph] at he ⊢
  omega

end Plane.Removal
end ConvexOrthogonal
