import ConvexOrthogonal.SeriesParallel.SameCut
import ConvexOrthogonal.PlaneGraphs.OuterRotation

/-! §4.4. At a marked cut only the local rotations need to be covered.
Their cycles determine the facial orbits. The first marked dart fixes
the start of the outer walk, and the second dart determines the split. -/
namespace ConvexOrthogonal
open Plane Plane.Outer
variable {E : Type} {G H : Plane E} {l r l' r' : Side E}

theorem SameRows.edges (rot : SameRows G.vertices H.vertices)
    (hp : G.Partitions) (hq : H.Partitions) : G.edges.Perm H.edges := by
  apply (List.perm_ext_iff_of_nodup hp.unique hq.unique).mpr
  intro e
  rw [← Plane.mem_darts (e,false) G.edges,← Plane.mem_darts (e,false) H.edges,
    ← hp.vertices.mem_iff,← hq.vertices.mem_iff]
  constructor
  · intro h
    obtain ⟨v,hv,hd⟩ := List.mem_flatten.mp h
    obtain ⟨w,hw,eq⟩ := rot.toRight _ hv
    exact List.mem_flatten.mpr ⟨_,hw,eq.mem_iff.mp hd⟩
  · intro h
    obtain ⟨v,hv,hd⟩ := List.mem_flatten.mp h
    obtain ⟨w,hw,eq⟩ := rot.toLeft _ hv
    exact List.mem_flatten.mpr ⟨_,hw,eq.mem_iff.mpr hd⟩

namespace SameCut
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

private theorem match_inner (hp : G.Partitions) (hq : H.Partitions)
    (hf : G.FollowsRotation) (hk : H.FollowsRotation)
    (rot : SameRows G.vertices H.vertices) (gn : ∀ f ∈ G.inner, f ≠ [])
    (eq : G.outer = H.outer) (a) (ha : a ∈ G.inner) :
    ∃ b ∈ H.inner, a.IsRotated b := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (gn a ha)
  have he := (mem_darts d _).mp (hp.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,List.mem_cons_of_mem _ ha,hd⟩))
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp (hq.walks.mem_iff.mpr
    ((mem_darts d _).mpr ((rot.edges hp hq).mem_iff.mp he)))
  rcases List.mem_cons.mp hb with rfl | hb
  · have nd := hp.walks.symm.nodup (Plane.darts_nodup _ hp.unique)
    rw [List.flatten_cons,List.nodup_append,eq] at nd
    exact (nd.2.2 _ hm _ (List.mem_flatten.mpr ⟨_,ha,hd⟩) rfl).elim
  exact ⟨b,hb,coincide hp hq hf hk rot (List.mem_cons_of_mem _ ha)
    (List.mem_cons_of_mem _ hb) hd hm⟩

theorem same_start {a b : List (Dart E)} (nd : a.Nodup)
    (rot : a.IsRotated b) (h : a.head? = b.head?) : a = b := by
  obtain ⟨x,y,rfl,rfl⟩ := split_rotation rot
  cases x with
  | nil => simp
  | cons i x =>
    cases y with
    | nil => simp
    | cons j y =>
      exact ((List.nodup_append.mp nd).2.2 _ List.mem_cons_self _ List.mem_cons_self
        (Option.some.inj h)).elim

theorem of_rotations (hp : G.Partitions) (hq : H.Partitions)
    (hf : G.FollowsRotation) (hk : H.FollowsRotation)
    (he : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hj : H.vertices.length + H.inner.length = H.edges.length + 1)
    (rot : SameRows G.vertices H.vertices)
    (gn : ∀ f ∈ G.inner, f ≠ []) (hn : ∀ f ∈ H.inner, f ≠ [])
    (g : G.outer = r.darts ++ l.darts) (h : H.outer = r'.darts ++ l'.darts)
    (a : l.start = l'.start) (b : r.start = r'.start) :
    SameCut G H ∧ l = l' ∧ r = r' := by
  have heads : G.outer.head? = H.outer.head? := by rw [g,h]; exact congrArg some b
  have eq := same_start hp.outer_nodup (coincide hp hq hf hk rot
    List.mem_cons_self List.mem_cons_self (d:=r.start)
    (by rw [g]; exact List.mem_append_left _ List.mem_cons_self)
    (by rw [h,b]; exact List.mem_append_left _ List.mem_cons_self)) heads
  have edges := rot.edges hp hq
  have len : G.inner.length = H.inner.length := by
    rw [rot.length,edges.length_eq] at he
    omega
  have inner : SameRows G.inner H.inner := by
    refine ⟨len,match_inner hp hq hf hk rot gn eq,?_⟩
    intro f hh
    obtain ⟨k,hk',ok⟩ := match_inner hq hp hk hf rot.symm hn eq.symm _ hh
    exact ⟨_,hk',ok.symm⟩
  refine ⟨⟨hp,hq,edges,rot,inner,eq⟩,?_⟩
  have nd := hp.outer_nodup
  rw [g] at nd
  have eh := g.symm.trans (eq.trans h)
  change r.darts ++ l.start :: l.rest = r'.darts ++ l'.start :: l'.rest at eh
  rw [← a] at eh
  obtain ⟨hr,hl⟩ := Route.split_unique nd eh
  cases l; cases l'; cases r; cases r'
  simp only [Side.darts,List.cons.injEq] at hr
  exact ⟨congrArg₂ Side.mk a hl,congrArg₂ Side.mk hr.1 hr.2⟩

end SameCut
end ConvexOrthogonal
