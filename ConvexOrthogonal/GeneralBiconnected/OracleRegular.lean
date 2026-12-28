import ConvexOrthogonal.GeneralBiconnected.OracleRotation
import ConvexOrthogonal.SeriesParallel.RegularBoundary

/-! §5.3. Simplicity of the expanded R-skeleton. In the skeleton
without the reference edge, a vertex contains no two darts of a
single edge, no face uses both darts of an edge, and each face meets
each vertex at most once. Child outer walks may revisit a vertex,
but their two individual sides with endpoints are simple. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {J E : Type} {S : Seam J E}

def Distinct (xs : List (J × Bank)) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 → x = y

structure Simple (vs fs : List (List (J × Bank))) : Prop where
  vertex : ∀ xs ∈ vs, Distinct xs
  face : ∀ xs ∈ fs, Distinct xs
  meet : ∀ vs' ∈ vs, ∀ fs' ∈ fs, ∀ x ∈ vs', ∀ y ∈ vs', x ∈ fs' → y ∈ fs' → x = y

def Regular (S : Seam J E) :=
  ∀ j, (S.item j).1.RegularBoundary (S.item j).2.left (S.item j).2.right

namespace Skeleton
variable (T : Skeleton S)
variable {x y : J × Bank} {d e : Dart E} {xs : List (J × Bank)} {ds : List (Dart E)}

private theorem outer_side (reg : S.Regular) (x : J × Bank) :
    (S.item x.1).1.SimpleFace (S.route x).darts := by
  rcases x with ⟨j,_|_⟩
  · exact (reg j).left.subset (fun _ hm => List.mem_cons_of_mem _ hm)
  · exact (reg j).right.subset (fun _ hm => List.mem_cons_of_mem _ hm)

private theorem child_vertex {j} (h : ds ∈ (T.branch j).others) :
    ds ∈ (S.item j).1.vertices :=
  (T.branch j).U.split.mem_iff.mpr (List.mem_cons_of_mem _
    ((T.branch j).split.mem_iff.mpr (List.mem_cons_of_mem _ h)))

private theorem vertex_owner {j} (h : ds ∈ (S.item j).1.vertices) (m : d ∈ ds) :
    S.owner d.1 = j :=
  S.home j d.1 ((Plane.mem_darts _ _).mp
    ((S.item j).2.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,h,m⟩)))

private theorem block_owner (h : d ∈ T.block x) : S.owner d.1 = x.1 :=
  S.home x.1 d.1 ((Plane.mem_darts _ _).mp
    ((T.branchAt x).vertices.mem_iff.mp (List.mem_append_left _ h)))

private theorem block_once (h : (S.item x.1).1.SimpleFace ds) (hd : d ∈ T.block x)
    (he : e ∈ T.block x) (a : d ∈ ds) (b : e ∈ ds) : d = e := by
  rw [block,Series.Branch.darts,← (T.branchAt x).block] at hd he
  exact h _ ((T.branchAt x).split.mem_iff.mpr List.mem_cons_self)
    _ (List.perm_append_comm.mem_iff.mp hd) _ (List.perm_append_comm.mem_iff.mp he) a b

private theorem meeting (reg : S.Regular) (h : d ∈ T.block x) (g : d ∈ (S.route y).darts) :
    x = y ∧ d = (S.route y).start := by
  have eq := (T.block_owner h).symm.trans (S.route_owner y g)
  rcases x with ⟨j,b⟩
  rcases y with ⟨k,c⟩
  change j = k at eq
  subst k
  suffices same : (j,b) = (j,c) by
    obtain rfl := (Prod.mk.inj same).2
    have head : (S.route (j,b)).start ∈ T.block (j,b) := by
      rw [← T.first]
      exact List.mem_cons_self
    exact ⟨rfl,T.block_once (outer_side reg _) h head g List.mem_cons_self⟩
  cases b <;> cases c
  · rfl
  · exact False.elim (Boundary.no_right (T.branch j).V (reg j) (S.item j).2.cut
      ((T.branch j).startV.trans (congrArg Side.start (T.left j))) _ g h)
  · exact False.elim (Boundary.no_left (T.branch j).U (reg j) (S.item j).2.cut
      ((T.branch j).startU.trans (congrArg Side.start (T.right j))) _ g h)
  · rfl

private theorem walk_simple (simple : Simple T.vertices (T.paths.outer :: T.inner))
    (reg : S.Regular) (hx : xs ∈ T.paths.outer :: T.inner) : T.graph.SimpleFace (S.walk xs) := by
  intro w hw d hd e he a b
  obtain ⟨x,mx,dx⟩ := List.mem_flatMap.mp a
  obtain ⟨y,my,ey⟩ := List.mem_flatMap.mp b
  rcases List.mem_append.mp hw with hv | hv
  · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,mi,di⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,mj,ej⟩ := List.mem_flatMap.mp he
    obtain ⟨rfl,rfl⟩ := T.meeting reg di dx
    obtain ⟨rfl,rfl⟩ := T.meeting reg ej ey
    rw [simple.meet _ hy _ hx _ mi _ mj mx my]
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
    have hv := T.child_vertex hj
    have xj := (S.route_owner _ dx).symm.trans (vertex_owner hv hd)
    have yj := (S.route_owner _ ey).symm.trans (vertex_owner hv he)
    obtain rfl := simple.face xs hx x mx y my (xj.trans yj.symm)
    rw [← xj] at hv
    exact outer_side reg x _ hv _ hd _ he dx ey

private theorem child_simple (simple : Simple T.vertices (T.paths.outer :: T.inner))
    (reg : S.Regular) {j} (hl : ds ∈ (S.item j).1.inner) : T.graph.SimpleFace ds := by
  have source {d} (hd : d ∈ ds) : S.owner d.1 = j :=
    S.edge_of_dart j (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hl,hd⟩))
  intro w hw d hd e he a b
  rcases List.mem_append.mp hw with hv | hv
  · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,mx,dx⟩ := List.mem_flatMap.mp hd
    obtain ⟨y,my,ey⟩ := List.mem_flatMap.mp he
    have xj := (T.block_owner dx).symm.trans (source a)
    have yj := (T.block_owner ey).symm.trans (source b)
    obtain rfl := simple.vertex ys hy x mx y my (xj.trans yj.symm)
    rw [← xj] at hl
    exact T.block_once ((reg _).inner ds hl) dx ey a b
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hv
    have hv := T.child_vertex hk
    have eq := (vertex_owner hv hd).symm.trans (source a)
    rw [eq] at hv
    exact (reg j).inner ds hl _ hv _ hd _ he a b

theorem regular (simple : Simple T.vertices (T.paths.outer :: T.inner))
    (reg : S.Regular) :
    T.graph.RegularBoundary (S.left T.paths) (S.right T.paths) := by
  have outer : T.graph.SimpleFace T.graph.outer := T.walk_simple simple reg List.mem_cons_self
  rw [T.cut] at outer
  refine ⟨?_,outer.subset ?_,outer.subset ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with ha | hb
    · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp ha
      exact T.walk_simple simple reg (List.mem_cons_of_mem _ hx)
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hb
      exact T.child_simple simple reg hj
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ h
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ h

end Skeleton
end ConvexOrthogonal.Oracle.Seam
