import ConvexOrthogonal.GeneralBiconnected.OracleAdjacency

/-! §5.3. Successor rule for the expanded skeleton. It suffices to
check the rule on the skeleton darts and on each separate child.
An arrival at a cut precedes the opposite bank's first dart in the
child and the next block's first dart in the expanded rotation. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {J E : Type} {S : Seam J E} {G : Plane E}

def opposite (x : J × Bank) : J × Bank :=
  (x.1,match x.2 with | .left => .right | .right => .left)

def Ordered (vs fs : List (List (J × Bank))) : Prop :=
  ∀ l ∈ fs, ∀ x y, CyclicNext l x y → ∃ w ∈ vs, CyclicNext w (opposite x) y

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
  obtain ⟨nr,nl⟩ := (separate (S.item j).2.partition (S.item j).2.cut).2 d tail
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
    rw [(S.item x.1).2.cut]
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
    rw [(S.item x.1).2.cut,T.first]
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
end ConvexOrthogonal.Oracle.Seam
