import ConvexOrthogonal.GeneralBiconnected.RigidLists
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-! §5.6. Rotation, simplicity and connectivity for expansions
of arbitrary branches. This version of the argument of §5.3 is
needed for ordinary rotation systems, including embeddings with
no admissible angle assignment. -/
namespace ConvexOrthogonal.Oracle.Patch
open Seam (Ordered opposite Simple Distinct separate)
variable {J E : Type} {S : Patch J E} {G : Plane E}

private theorem arriving (a : Series.Branch G) {d : Dart E}
    (h : G.Successor d a.d) : a.darts.getLast? = some d.twin := by
  obtain ⟨ds,hd,step⟩ := h
  have nd := a.partition.vertices.symm.nodup (Plane.darts_nodup _ a.partition.unique)
  obtain ⟨y,last⟩ : ∃ y, a.darts.getLast? = some y :=
    ⟨_,List.getLast?_eq_some_getLast (show a.darts ≠ [] by simp [Series.Branch.darts])⟩
  have prior := CyclicNext.wrap last (show a.darts.head? = some a.d from rfl)
  rw [Series.Branch.darts,← a.block] at prior
  have eq := CyclicNext.predecessor_unique nd
    (a.split.mem_iff.mpr List.mem_cons_self) hd prior.rotate step
  exact last.trans (congrArg some eq)

namespace Skeleton
variable (T : Skeleton S)
variable {i d : Dart E}

private theorem kept {x : J × Bank} (mem : x.1 ∈ S.keys) : (T.branchAt x).Retained T.graph := by
  have inside : x ∈ T.vertices.flatten := by
    apply T.atVertices.mem_iff.mpr
    exact List.mem_flatMap.mpr ⟨x.1,mem,by rcases x with ⟨_,_|_⟩ <;> simp⟩
  obtain ⟨xs,hx,he⟩ := List.mem_flatten.mp inside
  refine ⟨xs.flatMap T.block,List.mem_append_left _ (List.mem_map_of_mem hx),?_⟩
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp he
  exact ⟨a.flatMap T.block,b.flatMap T.block,by simp [List.append_assoc,block]⟩

private theorem keep_step (j : J) (mem : j ∈ S.keys) (step : (S.item j).1.Successor i d)
    (tail : d ∈ (S.item j).2.right.rest ++ (S.item j).2.left.rest ++ (S.item j).1.inner.flatten) :
    T.graph.Successor i d := by
  obtain ⟨nr,nl⟩ := (separate (S.item j).2.U.partition (cut_of (S.item j).2)).2 d tail
  obtain ⟨v,hv,link⟩ := step
  rcases List.mem_cons.mp ((T.branch j).U.split.mem_iff.mp hv) with rfl | hv
  · have ne : d ≠ (T.branch j).U.d := by rw [(T.branch j).startU,T.right]; exact nr
    exact (T.kept (x:=(j,.right)) mem).extend link ne
  rcases List.mem_cons.mp ((T.branch j).split.mem_iff.mp hv) with rfl | hv
  · have ne : d ≠ (T.branch j).V.d := by rw [(T.branch j).startV,T.left]; exact nl
    exact (T.kept (x:=(j,.left)) mem).extend link ne
  exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,mem,hv⟩),link⟩

private theorem within (x : J × Bank) (mem : x.1 ∈ S.keys)
    (follow : (S.item x.1).1.FollowsRotation) (pair : List.IsInfix [i,d] (S.route x).darts) :
    T.graph.Successor i d := by
  have tail : d ∈ (S.route x).rest := by
    obtain ⟨a,b,e⟩ := pair
    cases a <;> simp only [Side.darts,List.nil_append,List.cons_append,List.cons.injEq] at e <;>
      simp [← e.2]
  apply T.keep_step x.1 mem
  · apply follow _ List.mem_cons_self
    rw [(cut_of (S.item x.1).2)]
    apply CyclicNext.of_pair
    rcases x with ⟨_,_|_⟩
    · exact pair.trans List.infix_append_right
    · exact pair.trans List.infix_append_left
  · apply List.mem_append_left
    rcases x with ⟨_,_|_⟩
    · exact List.mem_append_right _ tail
    · exact List.mem_append_left _ tail

private theorem between {x y : J × Bank} (follow : (S.item x.1).1.FollowsRotation)
    (last : (S.route x).darts.getLast? = some i) (head : (S.route y).darts.head? = some d)
    (link : ∃ w ∈ T.vertices, CyclicNext w (opposite x) y) : T.graph.Successor i d := by
  have step : (S.item x.1).1.Successor i (T.branchAt (opposite x)).d := by
    apply follow _ List.mem_cons_self
    rw [(cut_of (S.item x.1).2),T.first]
    have edge : CyclicNext ((S.route (opposite x)).darts ++ (S.route x).darts) i
        (S.route (opposite x)).start :=
      CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl
    rcases x with ⟨_,_|_⟩
    · exact edge
    · exact edge.rotate
  obtain ⟨w,hw,cy⟩ := link
  have endBlock : (T.block (opposite x)).getLast? = some i.twin := arriving _ step
  have firstBlock : (T.block y).head? = some d := by
    rw [block,Series.Branch.darts,T.first]
    exact head
  exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem hw),cy.across T.block endBlock firstBlock⟩

theorem follows (order : Ordered T.vertices (T.paths.outer :: T.inner))
    (hf : ∀ j, (S.item j).1.FollowsRotation) : T.graph.FollowsRotation := by
  have expand (xs) (hx : xs ∈ T.paths.outer :: T.inner) (hm : S.walk xs ∈ T.graph.outer :: T.graph.inner)
      (i d) (step : CyclicNext (S.walk xs) i d) : T.graph.Successor i d := by
    have nd := T.partitions.walks.symm.nodup (Plane.darts_nodup _ T.edges_unique)
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hm
    rw [e,List.flatten_append,List.flatten_cons] at nd
    have one := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
    rcases CyclicNext.flat_cases (fun x => (S.route x).darts)
        (fun _ => by simp [Side.darts]) one step with
      ⟨x,mem,pair⟩ | ⟨x,y,cy,last,head⟩
    · have h := T.onWalks.mem_iff.mp (List.mem_flatten.mpr ⟨_,hx,mem⟩)
      obtain ⟨j,m,e⟩ := List.mem_flatMap.mp h
      have mj : x.1 ∈ S.keys := by simp at e; rcases e with rfl | rfl <;> exact m
      exact T.within x mj (hf _) pair
    · exact T.between (hf _) last head (order _ hx _ _ cy)
  intro ds hd i d step
  rcases List.mem_cons.mp hd with rfl | hm
  · exact expand _ List.mem_cons_self List.mem_cons_self _ _ step
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hm
    exact expand _ (List.mem_cons_of_mem _ hx) hd i d step
  · obtain ⟨j,hj,hds⟩ := List.mem_flatMap.mp hm
    exact T.keep_step j hj (hf j _ (List.mem_cons_of_mem _ hds) _ _ step)
      (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hds,step.mem_target⟩))

end Skeleton

def Regular (S : Patch J E) :=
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
    ((S.item j).2.U.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,h,m⟩)))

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
  · exact False.elim (Boundary.no_right (T.branch j).V (reg j) (cut_of (S.item j).2)
      ((T.branch j).startV.trans (congrArg Side.start (T.left j))) _ g h)
  · exact False.elim (Boundary.no_left (T.branch j).U (reg j) (cut_of (S.item j).2)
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


variable (B : Skeleton S)

def Contacts (i j : J) : Prop :=
  ∃ l ∈ B.vertices, ∃ a b, (i,a) ∈ l ∧ (j,b) ∈ l

private theorem occurrence {j : J} (hj : j ∈ S.keys) (b : Bank) :
    ∃ l ∈ B.vertices, (j,b) ∈ l := by
  apply List.mem_flatten.mp
  apply B.atVertices.mem_iff.mpr
  exact List.mem_flatMap.mpr ⟨j,hj,by cases b <;> simp⟩

private theorem key {j : J} {a l} (hl : l ∈ B.vertices) (h : (j,a) ∈ l) : j ∈ S.keys := by
  obtain ⟨k,hk,hx⟩ := List.mem_flatMap.mp
    (B.atVertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hl,h⟩))
  simp at hx
  rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hk

private theorem pole {j : J} (hj : j ∈ S.keys) (a : Bank) :
    ∃ l ∈ B.graph.vertices, B.block (j,a) ⊆ l := by
  obtain ⟨l,hl,hm⟩ := B.occurrence hj a
  exact ⟨l.flatMap B.block,List.mem_append_left _ (List.mem_map_of_mem hl),
    fun _ hd => List.mem_flatMap.mpr ⟨_,hm,hd⟩⟩

private theorem larger {j : J} (hj : j ∈ S.keys) {l} (hl : l ∈ (S.item j).1.vertices) :
    ∃ w ∈ B.graph.vertices, l ⊆ w := by
  rcases List.mem_cons.mp ((B.branch j).U.split.mem_iff.mp hl) with rfl | other
  · obtain ⟨w,hw,sub⟩ := B.pole hj .right
    refine ⟨_,hw,?_⟩
    change (B.branch j).U.darts ⊆ w at sub
    rw [Series.Branch.darts,← (B.branch j).U.block] at sub
    exact fun _ h => sub (List.perm_append_comm.mem_iff.mp h)
  rcases List.mem_cons.mp ((B.branch j).split.mem_iff.mp other) with rfl | rest
  · obtain ⟨w,hw,sub⟩ := B.pole hj .left
    refine ⟨_,hw,?_⟩
    change (B.branch j).V.darts ⊆ w at sub
    rw [Series.Branch.darts,← (B.branch j).V.block] at sub
    exact fun _ h => sub (List.perm_append_comm.mem_iff.mp h)
  · exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hj,rest⟩),List.Subset.refl _⟩

private theorem lift_walk {j : J} (hj : j ∈ S.keys) {d e}
    (p : Relation.EqvGen (S.item j).1.DartStep d e) :
    Relation.EqvGen B.graph.DartStep d e := by
  induction p with
  | rel x y h =>
    apply Relation.EqvGen.rel
    rcases h with ⟨l,hl,hx,hy⟩ | ⟨he,eq⟩
    · obtain ⟨w,hw,sub⟩ := B.larger hj hl
      exact .inl ⟨_,hw,sub hx,sub hy⟩
    · exact .inr ⟨List.mem_flatMap.mpr ⟨_,hj,he⟩,eq⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

private theorem start (j : J) (a : Bank) :
    (B.branchAt (j,a)).d ∈ Plane.darts (S.item j).1.edges :=
  (B.branchAt (j,a)).vertices.mem_iff.mp (List.mem_append_left _ List.mem_cons_self)

theorem connected (child : ∀ j ∈ S.keys, (S.item j).1.DartConnected)
    (join : ∀ i ∈ S.keys, ∀ j ∈ S.keys, Relation.EqvGen B.Contacts i j) :
    B.graph.DartConnected := by
  let anchor (i : J) := (B.branchAt (i,.right)).d
  have reach (i j) (p : Relation.EqvGen B.Contacts i j) :
      Relation.EqvGen B.graph.DartStep (anchor i) (anchor j) := by
    induction p with
    | rel i j h =>
      obtain ⟨l,hl,a,b,ha,hb⟩ := h
      have hi := B.key hl ha
      have hj := B.key hl hb
      have bridge : B.graph.DartStep (B.branchAt (i,a)).d (B.branchAt (j,b)).d :=
        .inl ⟨l.flatMap B.block,List.mem_append_left _ (List.mem_map_of_mem hl),
          List.mem_flatMap.mpr ⟨_,ha,List.mem_cons_self⟩,
          List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩⟩
      exact .trans _ _ _ (B.lift_walk hi (child i hi _ (B.start i .right) _ (B.start i a)))
        (.trans _ _ _ (.rel _ _ bridge)
          (B.lift_walk hj (child j hj _ (B.start j b) _ (B.start j .right))))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  intro d hd e he
  obtain ⟨i,hi,di⟩ := List.mem_flatMap.mp ((Plane.mem_darts _ _).mp hd)
  obtain ⟨j,hj,ej⟩ := List.mem_flatMap.mp ((Plane.mem_darts _ _).mp he)
  exact .trans _ _ _ (B.lift_walk hi
    (child _ hi d ((Plane.mem_darts _ _).mpr di) _ (B.start i .right)))
    (.trans _ _ _ (reach _ _ (join _ hi _ hj)) (B.lift_walk hj
      (child _ hj _ (B.start j .right) e ((Plane.mem_darts _ _).mpr ej))))


end Skeleton
end ConvexOrthogonal.Oracle.Patch
