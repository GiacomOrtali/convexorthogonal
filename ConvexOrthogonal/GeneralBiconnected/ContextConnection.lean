import ConvexOrthogonal.GeneralBiconnected.ContextFromEmbedding
import ConvexOrthogonal.SeriesParallel.RemovalConnectivity

/-! §4 le:21(b). Excursions outside a piece may be replaced by walks
around its outer face. Thus connectivity of every piece follows from
connectivity of the ambient graph. Changing only the embedding of a
fixed incidence graph preserves that property. -/
namespace ConvexOrthogonal
open Plane

namespace Lens.Embedding.Fixed
variable {E : Type} {G H : Plane E}

private theorem back {a b : List (List (Dart E))} (h : List.Forall₂ List.Perm a b)
    {w} (m : w ∈ b) : ∃ v ∈ a, v.Perm w := by
  induction h with
  | nil => contradiction
  | cons p _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,p⟩
    obtain ⟨v,hv,perm⟩ := ih m
    exact ⟨v,List.mem_cons_of_mem _ hv,perm⟩

theorem connected (same : Fixed G H) (g : G.DartConnected) : H.DartConnected := by
  obtain ⟨edges,a,verts,rows⟩ := same
  have sub : darts H.edges ⊆ darts G.edges := (edges.flatMap_right _).subset
  intro d hd e he
  have walk := g _ (sub hd) _ (sub he)
  clear hd he
  induction walk with
  | rel i j h =>
    apply Relation.EqvGen.rel
    rcases h with ⟨v,hv,hi,hj⟩ | ⟨m,eq⟩
    · obtain ⟨w,hw,p⟩ := back rows hv
      exact .inl ⟨w,verts.mem_iff.mpr hw,p.mem_iff.mpr hi,p.mem_iff.mpr hj⟩
    exact .inr ⟨edges.mem_iff.mpr m,eq⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

end Lens.Embedding.Fixed

namespace Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {k : J} {i : J × Bank} {d : Dart E}

private theorem to_anchor (m : d ∈ T.block i)
    (rot : (S.item i.1).1.FollowsRotation) :
    Relation.EqvGen (S.item i.1).1.DartStep d (S.item i.1).2.right.start := by
  let c := T.branchAt i
  have member {x} (a : x ∈ T.block i) : x ∈ c.before ++ c.after := by
    apply List.perm_append_comm.mem_iff.mp
    rw [c.block]
    exact a
  have anchor : (S.item i.1).2.right.start ∈ (S.item i.1).1.outer := by
    rw [(S.item _).2.cut]
    exact List.mem_append_left _ List.mem_cons_self
  exact .trans _ (S.route i).start _
    (.rel _ _ (.inl ⟨_,c.split.mem_iff.mpr List.mem_cons_self,member m,member (T.enters i)⟩))
    (face_connected c.partition rot List.mem_cons_self (S.route_darts i List.mem_cons_self) anchor)

theorem piece_connected (m : k ∈ S.keys) (rot : (S.item k).1.FollowsRotation)
    (conn : T.graph.DartConnected) : (S.item k).1.DartConnected := by
  classical
  let pin (d : Dart E) := if S.owner d.1 = k then d else (S.item k).2.right.start
  have pole {xs : List (J × Bank)} {x} (a : x ∈ xs.flatMap T.block) :
      Relation.EqvGen (S.item k).1.DartStep (pin x) (S.item k).2.right.start := by
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp a
    unfold pin
    rw [T.owner_block h]
    split
    next e =>
      subst k
      exact T.to_anchor h rot
    exact .refl _
  have project {x y} (p : Relation.EqvGen T.graph.DartStep x y) :
      Relation.EqvGen (S.item k).1.DartStep (pin x) (pin y) := by
    induction p with
    | rel x y h =>
      rcases h with ⟨v,hv,hx,hy⟩ | ⟨he,rfl⟩
      · rcases List.mem_append.mp hv with shared | hidden
        · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp shared
          exact .trans _ _ _ (pole hx) (.symm _ _ (pole hy))
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hidden
        have atJ {d} (md : d ∈ v) : S.owner d.1 = j :=
          S.home j _ ((mem_darts _ _).mp ((S.item j).2.partition.vertices.mem_iff.mp
            (List.mem_flatten.mpr ⟨_,(T.hidden hj).1,md⟩)))
        unfold pin
        rw [atJ hx,atJ hy]
        by_cases e : j = k
        · subst j
          rw [ite_eq_left rfl,ite_eq_left rfl]
          exact .rel _ _ (.inl ⟨_,(T.hidden hj).1,hx,hy⟩)
        rw [ite_eq_right e,ite_eq_right e]
        exact .refl _
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp he
      simp only [pin,Dart.twin,S.home j _ hj]
      by_cases e : j = k
      · subst j
        rw [ite_eq_left rfl,ite_eq_left rfl]
        exact .rel _ _ (.inr ⟨hj,rfl⟩)
      rw [ite_eq_right e,ite_eq_right e]
      exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  have sub : darts (S.item k).1.edges ⊆ darts T.graph.edges :=
    fun d hd => (mem_darts _ _).mpr (List.mem_flatMap.mpr ⟨_,m,(mem_darts _ _).mp hd⟩)
  intro x hx y hy
  have path := project (conn _ (sub hx) _ (sub hy))
  simpa only [pin,S.home k _ ((mem_darts _ _).mp hx),S.home k _ ((mem_darts _ _).mp hy),
    ite_true] using path

end Oracle.Seam.Skeleton
end ConvexOrthogonal
