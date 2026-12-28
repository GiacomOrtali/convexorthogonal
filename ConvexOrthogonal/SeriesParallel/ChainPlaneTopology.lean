import ConvexOrthogonal.SeriesParallel.ChainPlaneShape
import ConvexOrthogonal.SeriesParallel.RegularBoundary

/-! §4.1–4.2. The incidence representation of a chain follows its
cyclic rotations and has two simple open sides. Connectivity is proved
by following successive darts of its only face. -/

namespace ConvexOrthogonal.Chain.Path
variable {E : Type} {G : Plane E} {c : Path E}

private theorem joint_of_step {x y d : Dart E} {ds : List (Dart E)}
    (h : List.IsInfix [x,y] (d :: ds)) : [y,x.twin] ∈ joints d ds := by
  induction ds generalizing d with
  | nil => have := h.length_le; simp at this
  | cons e ds ih =>
    obtain ⟨i,j,h⟩ := h
    cases i with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.nil_append,List.cons.injEq] at h
      rw [joints,← h.1,← h.2.1]
      exact List.mem_cons_self
    | cons k i =>
      have he := (List.cons.inj h).2
      exact List.mem_cons_of_mem _ (ih ⟨i,j,he⟩)

private theorem reflect_pair {x y : Dart E} {l : List (Dart E)}
    (h : List.IsInfix [x,y] l) :
    List.IsInfix [y.twin,x.twin] (l.map Dart.twin).reverse := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨(j.map Dart.twin).reverse,(i.map Dart.twin).reverse,by simp [List.append_assoc]⟩

private theorem left_from_right (c : Path E) :
    (c.right.darts.map Dart.twin).reverse = c.left.darts := by
  rw [right,opposite_darts]
  simp [List.map_reverse,Function.comp_def,Dart.twin]

private theorem at_end (a b : Side E) (he : b.darts = (a.darts.map Dart.twin).reverse)
    {x} (hx : a.darts.getLast? = some x) : x.twin = b.start := by
  apply Option.some.inj
  have hh : b.darts.head? = some b.start := rfl
  rwa [he,List.head?_reverse,List.getLast?_map,hx] at hh

theorem Lists.follows (h : c.Lists G) : G.FollowsRotation := by
  intro l hl x y step
  rw [h.inner,List.mem_singleton] at hl
  subst l
  rw [h.outer] at step
  change CyclicNext (c.right.darts ++ c.left.darts) x y at step
  rcases step.append_cases (d := c.right.start) (e := c.left.start) rfl rfl with
    ir | il | ⟨last,rfl⟩ | ⟨last,rfl⟩
  · have old := reflect_pair ir
    rw [c.left_from_right] at old
    have hm : [x.twin,y] ∈ c.middle := by
      simpa only [middle,show y.twin.twin = y by simp [Dart.twin]] using joint_of_step old
    exact ⟨_,h.vertex.mpr (.inr (.inr hm)),[],[y],rfl,rfl⟩
  · have hm : [y,x.twin] ∈ c.middle := joint_of_step il
    exact ⟨_,h.vertex.mpr (.inr (.inr hm)),[y],[],rfl,rfl⟩
  · have he := at_end c.right c.left c.left_from_right.symm last
    rw [he]
    exact ⟨_,h.vertex.mpr (.inr (.inl rfl)),[],[],rfl,rfl⟩
  · have he := at_end c.left c.right (opposite_darts _) last
    rw [he]
    exact ⟨_,h.vertex.mpr (.inl rfl),[],[],rfl,rfl⟩

private theorem joint_sides (x : Dart E) (ds : List (Dart E)) {w} (h : w ∈ joints x ds) :
    ∃ d ∈ ds, ∃ e ∈ (opposite ⟨x,ds⟩).rest, w = [d,e] := by
  induction ds generalizing x with
  | nil => contradiction
  | cons y ds ih =>
    rw [(opposite_step x y ds).2]
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨y,List.mem_cons_self,x.twin,by simp,rfl⟩
    · obtain ⟨d,hd,e,he,eq⟩ := ih y hm
      exact ⟨d,List.mem_cons_of_mem _ hd,e,List.mem_append_left _ he,eq⟩

private theorem simple (h : c.Lists G) {l : List (Dart E)}
    (avoid : (∀ x ∈ c.left.rest, x ∉ l) ∨ (∀ x ∈ c.right.rest, x ∉ l)) :
    G.SimpleFace l := by
  intro w hw x hx y hy xl yl
  rcases h.vertex.mp hw with rfl | rfl | hm
  · exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  · exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  obtain ⟨d,hd,e,he,rfl⟩ := joint_sides c.left.start c.left.rest hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases avoid with a | b
  · exact (hx.resolve_left fun eq => a d hd (eq ▸ xl)).trans
      (hy.resolve_left fun eq => a d hd (eq ▸ yl)).symm
  · exact (hx.resolve_right fun eq => b e he (eq ▸ xl)).trans
      (hy.resolve_right fun eq => b e he (eq ▸ yl)).symm

theorem Lists.regular (h : c.Lists G) : G.RegularBoundary c.left c.right := by
  have nd := List.nodup_append.mp h.nodup
  refine ⟨by simp [h.inner],simple h (.inr ?_),simple h (.inl ?_)⟩
  · intro x hx hm
    rcases List.mem_cons.mp hm with e | hi
    · exact (List.nodup_cons.mp nd.1).1 (e ▸ hx)
    · exact nd.2.2 x (List.mem_cons_of_mem _ hx) x hi rfl
  · intro x hx hm
    rcases List.mem_cons.mp hm with e | hi
    · exact (List.nodup_cons.mp nd.2.1).1 (e ▸ hx)
    · exact nd.2.2 x hi x (List.mem_cons_of_mem _ hx) rfl

private theorem reach {x d : Dart E} {ds : List (Dart E)}
    (steps : ∀ i j, List.IsInfix [i,j] (d :: ds) → Relation.EqvGen G.DartStep i j)
    (hx : x ∈ d :: ds) : Relation.EqvGen G.DartStep d x := by
  induction ds generalizing d with
  | nil => rw [List.mem_singleton.mp hx]; exact .refl _
  | cons y ds ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact .refl _
    · apply Relation.EqvGen.trans _ y _ (steps _ _ ⟨[],ds,rfl⟩)
      exact ih (fun i j e => steps _ _ (e.trans ⟨[d],[],by simp⟩)) hm

theorem Lists.connected (h : c.Lists G) : G.DartConnected := by
  have pm := h.partition.walks
  rw [h.inner,List.flatten_cons,List.flatten_nil,List.append_nil] at pm
  have fromStart (x : Dart E) (hx : x ∈ Plane.darts G.edges) :
      Relation.EqvGen G.DartStep c.right.start x := by
    have hm := pm.mem_iff.mpr hx
    rw [h.outer] at hm
    apply reach (ds := c.right.rest ++ c.left.darts) _ hm
    intro i j e
    have link : List.IsInfix [i,j] G.outer := by rw [h.outer]; exact e
    have edge := (Plane.mem_darts i _).mp (pm.mem_iff.mp (link.subset List.mem_cons_self))
    obtain ⟨w,hw,hn⟩ := h.follows _ List.mem_cons_self i j (CyclicNext.of_pair link)
    have mem : i.twin ∈ w := by obtain ⟨_,_,eq,_⟩ := hn; simp [eq]
    exact .trans _ i.twin _ (.rel _ _ (.inr ⟨edge,rfl⟩))
      (.rel _ _ (.inl ⟨w,hw,mem,hn.mem_target⟩))
  exact fun x hx y hy => .trans _ _ _ (.symm _ _ (fromStart x hx)) (fromStart y hy)

end ConvexOrthogonal.Chain.Path
