import ConvexOrthogonal.GeneralBiconnected.BoundaryDescend

/-! §4.1 le:boundary-faces. The external SPQR order assertion
specifies the vertex rotations for each trial. The trial edge
need not touch the outer face of the given embedding. -/
namespace ConvexOrthogonal
open Plane Plane.Outer
variable {E : Type} {G H : Plane E}
namespace Plane
private theorem face_nodup (hp : G.Partitions) {a} (ha : a ∈ G.outer :: G.inner) : a.Nodup := by
  have nd := hp.walks.symm.nodup (Plane.darts_nodup _ hp.unique)
  obtain ⟨b,c,e⟩ := List.mem_iff_append.mp ha
  rw [e,List.flatten_append,List.flatten_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

private theorem coincide (hp : G.Partitions) (hq : H.Partitions)
    (hf : G.FollowsRotation) (hk : H.FollowsRotation)
    (rot : SameRows G.vertices H.vertices)
    {a b : List (Dart E)} {d : Dart E}
    (ha : a ∈ G.outer :: G.inner) (hb : b ∈ H.outer :: H.inner)
    (da : d ∈ a) (db : d ∈ b) : a.IsRotated b := by
  classical
  have ha' : Cycle (rotation H ∘ Dart.twin) a := by
    apply cycle_of_next
    intro x y st
    obtain ⟨v,hv,hs⟩ := hf _ ha x y st
    obtain ⟨w,hw,eq⟩ := rot.toRight _ hv
    obtain ⟨i,j,rfl,rfl⟩ := split_rotation eq
    exact (vertex_cycle hq hw).next hs.rotate
  exact ha'.intersect (face_cycle hq hk hb) (face_nodup hp ha) (face_nodup hq hb) da db

theorem Embeds.copy_face {B : Plane E}
    (hg : Embeds B G) (hh : Embeds B H) (rot : SameRows G.vertices H.vertices)
    {a : List (Dart E)} (ha : a ∈ G.outer :: G.inner) :
    H.ContainsWalk a := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil a (by
    have := hg.faceSize _ ha
    intro e
    rw [e] at this
    contradiction)
  have he := (mem_darts d _).mp (hg.part.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,ha,hd⟩))
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp (hh.part.walks.mem_iff.mpr
    ((mem_darts d _).mpr (hh.edges.mem_iff.mpr (hg.edges.mem_iff.mp he))))
  have e := coincide hg.part hh.part hg.rot hh.rot rot ha hb hd hm
  exact ⟨b,hb,e⟩

end Plane
namespace SPQR.Trial
variable {N V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {A : Wire D → Frame E → Prop} {t : Trial D}

theorem carries (hi : Input H) (h : Situated H L F A t.wire) (poles : (t.root L).At H)
    (orders : t.Orders H A) (hg : Embeds H G) : G.Carries (F t.wire) := by
  obtain ⟨f,choice,rot⟩ := orders G hg
  obtain ⟨_,K,l,m,pk,z⟩ := h.builds f choice
  let c := z.branch
  have cmp : SameRows G.vertices (c.insertEdge t.dart).vertices := by
    rw [show (c.insertEdge t.dart).vertices = f.close t.dart from z.close_eq t.dart]
    exact rot
  have hk := rejoin hi h poles c pk
  have one : G.ContainsWalk (t.dart.twin :: c.left.darts) :=
    hk.copy_face hg cmp.symm (List.mem_cons_of_mem _ List.mem_cons_self)
  have two : G.ContainsWalk (t.dart :: c.right.darts) :=
    hk.copy_face hg cmp.symm List.mem_cons_self
  exact ⟨K,c.left,c.right,pk,one.path.infix ⟨[t.dart.twin],[],by simp⟩,two.path.infix ⟨[t.dart],[],by simp⟩,
    fun _ m => hk.copy_face hg cmp.symm
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))⟩

end SPQR.Trial
end ConvexOrthogonal
