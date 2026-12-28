import ConvexOrthogonal.SeriesParallel.Routes
import ConvexOrthogonal.SeriesParallel.BoundaryConnectivity

/-!
§4.1 `le:boundary-faces` and `le:22`. At an intermediate vertex the
counterclockwise rotation stays unchanged. At the pole u, the block of
the expansion is followed by at least one exterior dart. In the complete
graph this forces the walk arriving on L to leave u along an exterior
dart. If the face also contained the initial dart of R, it would visit u
twice. The standard simple-boundary property is required only on faces
of the full graph G. No simplicity or separation assertion for the
expansion or the augmented graph is assumed.
-/

namespace ConvexOrthogonal

namespace CyclicNext
variable {α : Type} {x y : α} {l a b : List α}

theorem wrap (hx : l.getLast? = some x) (hy : l.head? = some y) :
    CyclicNext l x y := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  exact ⟨u,[],rfl,hy⟩

theorem wrap_at_cut (hx : (b ++ a).getLast? = some x) (hy : (b ++ a).head? = some y) :
    CyclicNext (a ++ b) x y := by
  by_cases ea : a = []
  · subst a; simpa using wrap hx hy
  by_cases eb : b = []
  · subst b; simpa using wrap hx hy
  obtain ⟨i,hi⟩ : ∃ i, a.getLast? = some i := ⟨_,List.getLast?_eq_some_getLast ea⟩
  obtain ⟨j,hj⟩ : ∃ j, b.head? = some j := ⟨_,List.head?_eq_some_head eb⟩
  rw [List.getLast?_append, hi, Option.some_or] at hx
  rw [List.head?_append, hj, Option.some_or] at hy
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj hy
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp hi
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hj
  exact ⟨u,j::v,by simp,rfl⟩

theorem rotate (h : CyclicNext (a ++ b) x y) : CyclicNext (b ++ a) x y := by
  obtain ⟨u,v,he,hn⟩ := h
  cases v with
  | nil =>
    apply wrap_at_cut
    · rw [he,List.getLast?_append]; rfl
    · rw [he]; exact hn
  | cons z zs =>
    have hy : z = y := Option.some.inj hn
    subst z
    exact Route.along_rotate b a x y ⟨u,zs,by simp [he]⟩

theorem reverse (h : CyclicNext l x y) : CyclicNext l.reverse y x := by
  obtain ⟨u,v,rfl,hn⟩ := h
  cases v with
  | nil =>
    apply wrap
    · rw [List.getLast?_reverse]; exact hn
    · rw [List.head?_reverse,List.getLast?_append]; rfl
  | cons z zs =>
    have hy : z = y := Option.some.inj hn
    subst z
    exact ⟨zs.reverse, x :: u.reverse, by simp, rfl⟩

theorem predecessor_unique {ls : List (List α)} {z : α}
    (hn : ls.flatten.Nodup) (ha : a ∈ ls) (hb : b ∈ ls)
    (hp : CyclicNext a x z) (hq : CyclicNext b y z) : x = y := by
  have hr := (List.reverse_perm ls.flatten).symm.nodup hn
  rw [List.reverse_flatten] at hr
  exact Route.across_blocks hr (by simp [ha]) (by simp [hb]) hp.reverse hq.reverse

end CyclicNext

theorem CyclicFactor.subset {α : Type} {x l : List α} (h : CyclicFactor x l) : x ⊆ l := by
  obtain ⟨a,b,rfl,hi⟩ := h
  exact fun _ hx => List.perm_append_comm.mem_iff.mp (hi.subset hx)

namespace Plane
variable {E : Type} {G H : Plane E}

/-- A simple facial boundary has at most one departing dart at each vertex.
Dart uniqueness itself follows separately from the partition condition. -/
def SimpleFace (G : Plane E) (l : List (Dart E)) : Prop :=
  ∀ v ∈ G.vertices, ∀ x ∈ v, ∀ y ∈ v, x ∈ l → y ∈ l → x = y

/-- At every intermediate vertex of a side, the two embeddings have the
same cyclic order. This imposes nothing at the initial and final poles. -/
def Unchanged (H G : Plane E) (p : Side E) : Prop :=
  ∀ y ∈ p.rest, ∀ w ∈ H.vertices, y ∈ w → ∃ a b, w = a ++ b ∧ b ++ a ∈ G.vertices

theorem Unchanged.along {p : Side E} (h : H.Unchanged G p)
    (hf : H.FollowsRotation) (ho : List.IsInfix p.darts H.outer) :
    Route.Along G.Successor p.darts := by
  intro x y he
  have hy : y ∈ p.rest := by
    obtain ⟨a,b,he⟩ := he
    cases a with
    | nil =>
      simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he
      simp [← he.2]
    | cons z zs =>
      simp only [Side.darts, List.cons_append, List.cons.injEq] at he
      simp [← he.2]
  have hx : CyclicNext H.outer x y := by
    simpa using Route.along_rotate [] H.outer x y (by simpa using he.trans ho)
  obtain ⟨w, hw, hn⟩ := hf H.outer (by simp) x y hx
  have hyw : y ∈ w := by
    obtain ⟨i,j,e,_⟩ := hn.reverse
    rw [← List.mem_reverse, e]
    simp
  obtain ⟨a,b,rfl,hv⟩ := h y hy w hw hyw
  exact ⟨_, hv, hn.rotate⟩

theorem Partitions.outer_nodup (h : H.Partitions) : H.outer.Nodup := by
  have hn := h.walks.symm.nodup (darts_nodup _ h.unique)
  rw [List.flatten_cons] at hn
  exact (List.nodup_append.mp hn).1

theorem Partitions.face_of_side (h : G.Partitions) (hf : G.FollowsRotation)
    (hh : H.Partitions) (rh : H.FollowsRotation) (hs : H.edges ⊆ G.edges)
    {p : Side E} (ho : List.IsInfix p.darts H.outer) (hi : H.Unchanged G p) :
    ∃ l ∈ G.outer :: G.inner, CyclicFactor p.darts l := by
  have hm : p.start ∈ H.outer := ho.subset (by simp [Side.darts])
  have hd : p.start ∈ darts H.edges :=
    hh.walks.mem_iff.mp (List.mem_flatten.mpr ⟨H.outer,by simp,hm⟩)
  have he := hs ((mem_darts _ _).mp hd)
  obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp (h.walks.mem_iff.mpr ((mem_darts p.start _).mpr he))
  exact ⟨l, hl, follows_face h hf hl hx (hh.outer_nodup.sublist ho.sublist) (hi.along rh ho)⟩

end Plane

namespace PortRecord
variable {E : Type} {G H : Plane E} {u : PoleSpec (Dart E)} {r : PortRecord u}

/-- The whole record, including the exterior block, occurs in G. The cut
of the vertex list of G is immaterial. No sector condition is needed. -/
def Installed (r : PortRecord u) (G : Plane E) : Prop :=
  ∃ a b, a ++ b ∈ G.vertices ∧ b ++ a = r.order

/-- Identify the arriving dart by walking backwards at the cut. -/
theorem arriving {x d : Dart E} (ho : PartialShape.PoleOrder H d r.block)
    (hh : H.Partitions) (hx : H.Successor x d) :
    r.block.getLast? = some x.twin := by
  obtain ⟨he, a,b,hm,eq⟩ := ho
  have hn := hh.vertices.symm.nodup (Plane.darts_nodup _ hh.unique)
  have he' : r.block ≠ [] := by intro h; simp [h] at he
  obtain ⟨y,hy⟩ : ∃ y, r.block.getLast? = some y := ⟨_,List.getLast?_eq_some_getLast he'⟩
  have hcy : CyclicNext (a ++ b) y d :=
    CyclicNext.wrap_at_cut (by rwa [eq]) (by rwa [eq])
  obtain ⟨w, hw, hnext⟩ := hx
  rw [← CyclicNext.predecessor_unique hn hm hw hcy hnext]
  exact hy

/-- In a simple face the incoming side and outgoing side cannot occur
together. The first exterior dart after the block witnesses a second
visit to the pole if the same face also contains d. -/
theorem separated {x d : Dart E} {l : List (Dart E)}
    (hi : r.Installed G) (hd : r.block.head? = some d) (hx : r.block.getLast? = some x.twin)
    (hg : G.Partitions) (rg : G.FollowsRotation) (hl : l ∈ G.outer :: G.inner)
    (hs : G.SimpleFace l) (arrive : x ∈ l) : d ∉ l := by
  obtain ⟨a,b,hm,eq⟩ := hi
  have hre : r.rest ≠ [] := by
    apply List.length_pos_iff.mp
    rw [r.rest_perm.length_eq]
    exact List.length_pos_iff.mpr u.outside_ne
  obtain ⟨y, hy⟩ : ∃ y, r.rest.head? = some y := ⟨_,List.head?_eq_some_head hre⟩
  obtain ⟨i,hi⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨j,hj⟩ := List.head?_eq_some_iff.mp hy
  have hnext : G.Successor x y := by
    refine ⟨a ++ b, hm, Route.along_rotate a b x.twin y ?_⟩
    exact ⟨i,j,by simp [eq,order,hi,hj]⟩
  obtain ⟨z,hz,hzy⟩ := Route.next_exists arrive
  have he := hg.successor_unique (rg l hl x z hzy) hnext
  subst z
  have hd' : d ∈ r.block := by obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hd; simp [ht]
  have hy' : y ∈ r.rest := by simp [hj]
  have mem (k : Dart E) (hk : k ∈ r.order) : k ∈ a ++ b :=
    List.perm_append_comm.mem_iff.mp (by rwa [eq])
  intro hdl
  have hdy := hs _ hm d (mem d (List.mem_append.mpr (.inl hd')))
    y (mem y (List.mem_append.mpr (.inr hy'))) hdl hz
  exact (List.nodup_append.mp r.nodup).2.2 d hd' y hy' hdy

end PortRecord

namespace Plane
variable {E : Type} {G H : Plane E} {u : PoleSpec (Dart E)} {r : PortRecord u}

/-- The two boundary paths occur as factors of *distinct* faces of G,
provided the local rotations at their internal vertices are preserved and
the exterior darts are inserted at the pole. Only one pole is needed.
This proves the separation argument of `le:boundary-faces` on embeddings
given by dart lists. It is independent of every cost and angle. -/
theorem distinct_faces (L R : Side E) (hh : H.Partitions) (cut : H.outer = R.darts ++ L.darts) (hg : G.Partitions) (rg : G.FollowsRotation)
    (rh : H.FollowsRotation) (sub : H.edges ⊆ G.edges)
    (simple : ∀ l ∈ G.outer :: G.inner, G.SimpleFace l)
    (hl : H.Unchanged G L) (hr : H.Unchanged G R)
    (hu : PartialShape.PoleOrder H R.start r.block) (hi : r.Installed G) :
    ∃ l ∈ G.outer :: G.inner, ∃ k ∈ G.outer :: G.inner, l ≠ k ∧
      CyclicFactor L.darts l ∧ CyclicFactor R.darts k := by
  have left : List.IsInfix L.darts H.outer := by rw [cut]; exact List.infix_append_right
  have right : List.IsInfix R.darts H.outer := by rw [cut]; exact List.infix_append_left
  obtain ⟨l,hfl,hleft⟩ := hg.face_of_side rg hh rh sub left hl
  obtain ⟨k,hfk,hright⟩ := hg.face_of_side rg hh rh sub right hr
  refine ⟨l,hfl,k,hfk,?_,hleft,hright⟩
  rintro rfl
  have hn : L.darts ≠ [] := by simp [Side.darts]
  obtain ⟨x,hx⟩ : ∃ x, L.darts.getLast? = some x :=
    ⟨_, List.getLast?_eq_some_getLast hn⟩
  have hxn : H.Successor x R.start := by
    apply rh H.outer (by simp)
    rw [cut]
    apply CyclicNext.wrap
    · rw [List.getLast?_append, hx, Option.some_or]
    · rfl
  have hb := PortRecord.arriving hu hh hxn
  have hm : x ∈ L.darts := by
    obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp hx
    simp [ha]
  exact PortRecord.separated hi hu.1 hb hg rg hfl (simple _ hfl)
    (hleft.subset hm) (hright.subset (by simp [Side.darts]))

end Plane

namespace PartialShape
variable {E : Type} {G H : Plane E} {u : PoleSpec (Dart E)} {r : PortRecord u}

/-- Specialization to a partial orthogonal representation. -/
theorem distinct_faces (p : PartialShape H) (hg : G.Partitions) (rg : G.FollowsRotation)
    (rh : H.FollowsRotation) (sub : H.edges ⊆ G.edges)
    (simple : ∀ l ∈ G.outer :: G.inner, G.SimpleFace l)
    (hl : H.Unchanged G p.left) (hr : H.Unchanged G p.right)
    (hu : PoleOrder H p.right.start r.block) (hi : r.Installed G) :
    ∃ l ∈ G.outer :: G.inner, ∃ k ∈ G.outer :: G.inner, l ≠ k ∧
      CyclicFactor p.left.darts l ∧ CyclicFactor p.right.darts k :=
  Plane.distinct_faces p.left p.right p.partition p.cut hg rg rh sub simple hl hr hu hi

end PartialShape

end ConvexOrthogonal
