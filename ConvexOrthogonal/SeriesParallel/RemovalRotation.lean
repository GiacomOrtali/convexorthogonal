import ConvexOrthogonal.SeriesParallel.RootInsertion

/-! §4.1 and §4.4. Deletion or insertion of the real reference edge.
The two former successors d and dᵗ are replaced by the starts of L and
R respectively. The same replacement acts on facial and vertex walks.
Thus the rotation rule is equivalent before and after the operation. -/
namespace ConvexOrthogonal.Plane.Removal
variable {E : Type} {G : Plane E} {d x y : Dart E} {l : List (Dart E)}

private def NextIn (ls : List (List (Dart E))) (x y : Dart E) : Prop :=
  ∃ l ∈ ls, CyclicNext l x y

private theorem next_mem (step : CyclicNext l x y) : x ∈ l ∧ y ∈ l := by
  constructor
  · obtain ⟨_,_,rfl,_⟩ := step; simp
  · obtain ⟨_,_,e,_⟩ := step.reverse; rw [← List.mem_reverse,e]; simp

private theorem next_unique {ls : List (List (Dart E))} {z : Dart E}
    (nd : ls.flatten.Nodup) (h : NextIn ls x y) (k : NextIn ls x z) : y = z := by
  obtain ⟨_,hl,hs⟩ := h
  obtain ⟨_,hm,ht⟩ := k
  exact Route.across_blocks nd hl hm hs ht

private theorem skip {xs more : List (Dart E)} {a b : Dart E}
    (h : After l a (b :: xs)) (hx : x ∈ b :: xs)
    (hy : (more ++ (b :: xs)).head? = some y) :
    (CyclicNext l x a ∧ CyclicNext ((b :: xs) ++ more) x y) ∨
      ∃ z ∈ xs, CyclicNext l x z ∧ CyclicNext ((b :: xs) ++ more) x z := by
  obtain ⟨u,v,rfl,eq⟩ := h
  have shift {z} (hs : CyclicNext ((b :: xs) ++ [a]) x z) :
      CyclicNext (u ++ a :: v) x z := by
    rw [eq,List.append_assoc] at hs
    have := hs.rotate
    simpa only [List.append_assoc,List.singleton_append] using this
  obtain ⟨p,q,e⟩ := List.mem_iff_append.mp hx
  cases q with
  | nil =>
    left
    constructor
    · apply shift
      rw [e]
      exact ⟨p,[a],by simp,rfl⟩
    · exact (CyclicNext.wrap (l:=more ++ (b :: xs))
        (by rw [e]; simp) hy).rotate
  | cons z zs =>
    have hz : z ∈ xs := by
      cases p <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at e <;> simp [e.2]
    right
    refine ⟨z,hz,shift ?_,?_⟩
    · rw [e]; exact ⟨p,z :: (zs ++ [a]),by simp,rfl⟩
    · rw [e]; exact ⟨p,z :: (zs ++ more),by simp,rfl⟩

variable (r : Removal G d)

private def Change (a b : Dart E) : Prop :=
  (a = d ∧ b = r.L.start) ∨ (a = d.twin ∧ b = r.R.start) ∨
  (a = b ∧ a.1 ≠ d.1 ∧ a ≠ r.L.start ∧ a ≠ r.R.start)

private theorem injective (hp : G.Partitions) {a b c f : Dart E}
    (h : r.Change a b) (k : r.Change c f) : a = c ↔ b = f := by
  have := (r.walk_distinct hp).1
  have : d ≠ d.twin := by obtain ⟨_,b⟩ := d; cases b <;> simp [Dart.twin]
  unfold Change at h k
  have : d.twin.1 = d.1 := rfl
  grind

private theorem carry {ls ks : List (List (Dart E))} (x : Dart E)
    {w : List (Dart E)} (hw : w ∈ ls) (hk : w ∈ ks) (hx : x ∈ w)
    (hc : ∀ z ∈ w, r.Change z z) :
    ∃ a b, NextIn ls x a ∧ NextIn ks x b ∧ r.Change a b := by
  obtain ⟨z,hz,step⟩ := Route.next_exists hx
  exact ⟨z,z,⟨w,hw,step⟩,⟨w,hk,step⟩,hc z hz⟩

private theorem shift {ls ks : List (List (Dart E))}
    {a b c : Dart E} {xs more : List (Dart E)}
    (hl : l ∈ ls) (h : After l a (b :: xs)) (hx : x ∈ b :: xs)
    (hy : (more ++ (b :: xs)).head? = some c) (hc : r.Change a c)
    (hi : ∀ z ∈ xs, r.Change z z)
    (hk : ∀ y, CyclicNext ((b :: xs) ++ more) x y → NextIn ks x y) :
    ∃ i j, NextIn ls x i ∧ NextIn ks x j ∧ r.Change i j := by
  rcases skip h hx hy with ⟨old,new⟩ | ⟨z,hz,old,new⟩
  · exact ⟨a,c,⟨l,hl,old⟩,hk c new,hc⟩
  · exact ⟨z,z,⟨l,hl,old⟩,hk z new,hi z hz⟩

private theorem walks (hp : G.Partitions) (hx : x ∈ darts r.edges) :
    ∃ a b, NextIn (G.outer :: G.inner) x a ∧
      NextIn (r.graph.outer :: r.inner) x b ∧ r.Change a b := by
  have keep (i : Dart E) (hi : i ∈ r.R.rest ++ r.L.rest ++ r.inner.flatten) :
      r.Change i i := by
    have he := (r.walk_distinct hp).2 i hi
    refine .inr (.inr ⟨rfl,r.face_dart_ne hp ?_,he.2,he.1⟩)
    simp only [List.mem_append] at hi
    rcases hi with (h|h)|h <;> simp [graph,Side.darts,h]
  obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp ((r.partitions hp).walks.mem_iff.mpr hx)
  rcases List.mem_cons.mp hw with rfl | hw
  · rcases List.mem_append.mp hx with hr | hl
    · exact r.shift (more:=r.L.darts) List.mem_cons_self r.outerCut hr
        (c:=r.L.start) rfl (.inl ⟨rfl,rfl⟩) (fun _ h => keep _ (by simp [h]))
        (fun _ h => ⟨_,List.mem_cons_self,h⟩)
    · exact r.shift (more:=r.R.darts) (List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self))
        r.innerCut hl (c:=r.R.start) rfl (.inr (.inl ⟨rfl,rfl⟩)) (fun _ h => keep _ (by simp [h]))
        (fun _ h => ⟨_,List.mem_cons_self,h.rotate⟩)
  · exact r.carry x (List.mem_cons_of_mem _ (r.fs.mem_iff.mpr (List.mem_cons_of_mem _ hw)))
      (List.mem_cons_of_mem _ hw) hx (fun _ h =>
        keep _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hw,h⟩)))

private theorem vertex_steps (hp : G.Partitions) (hx : x ∈ darts r.edges) :
    ∃ a b, NextIn G.vertices x a ∧ NextIn r.graph.vertices x b ∧ r.Change a b := by
  have keep (i : Dart E) (hi : i ∈ r.ur ++ r.vr ++ r.vertices.flatten) :
      r.Change i i := by
    have he := (r.vertex_distinct hp).2 i hi
    refine .inr (.inr ⟨rfl,r.vertex_dart_ne hp ?_,he.2,he.1⟩)
    simp only [List.mem_append] at hi
    rcases hi with (h|h)|h <;> simp [graph,h]
  obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp ((r.partitions hp).vertices.mem_iff.mpr hx)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact r.shift (more:=[]) (r.vs.mem_iff.mpr List.mem_cons_self)
      r.atU hx (c:=r.R.start) rfl (.inr (.inl ⟨rfl,rfl⟩)) (fun _ h => keep _ (by simp [h]))
      (fun _ h => ⟨_,List.mem_cons_self,by simpa using h⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact r.shift (more:=[]) (r.vs.mem_iff.mpr (by simp))
      r.atV hx (c:=r.L.start) rfl (.inl ⟨rfl,rfl⟩) (fun _ h => keep _ (by simp [h]))
      (fun _ h => ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by simpa using h⟩)
  · exact r.carry x (r.vs.mem_iff.mpr (by simp [hw]))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) hx (fun _ h =>
        keep _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hw,h⟩)))

private theorem retained (hp : G.Partitions) (hx : x ∈ darts r.edges) :
    (∀ y, NextIn (G.outer :: G.inner) x y → NextIn G.vertices x.twin y) ↔
      (∀ y, NextIn (r.graph.outer :: r.inner) x y → NextIn r.graph.vertices x.twin y) := by
  obtain ⟨a,b,ha,hb,ab⟩ := r.walks hp hx
  obtain ⟨c,f,hc,hf,cf⟩ := r.vertex_steps hp ((mem_darts x.twin _).mpr ((mem_darts x _).mp hx))
  have hg := darts_nodup _ hp.unique
  have hk := darts_nodup _ (r.partitions hp).unique
  constructor
  · intro step y hy
    have eq := next_unique (hp.vertices.symm.nodup hg) (step a ha) hc
    rw [next_unique ((r.partitions hp).walks.symm.nodup hk) hy hb,
      (r.injective hp ab cf).mp eq]
    exact hf
  · intro step y hy
    have eq := next_unique ((r.partitions hp).vertices.symm.nodup hk) (step b hb) hf
    rw [next_unique (hp.walks.symm.nodup hg) hy ha,(r.injective hp ab cf).mpr eq]
    exact hc

theorem rotation_iff (hp : G.Partitions) : G.FollowsRotation ↔ r.graph.FollowsRotation := by
  constructor
  · intro h l hl x y step
    have hx := (r.partitions hp).walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨l,hl,(next_mem step).1⟩)
    exact (r.retained hp hx).mp (fun _ ⟨l,hl,s⟩ => h _ hl _ _ s) y ⟨_,hl,step⟩
  · intro h l hl x y step
    have hx := hp.walks.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,(next_mem step).1⟩)
    have nd := hp.walks.symm.nodup (darts_nodup _ hp.unique)
    rcases List.mem_cons.mp (r.es.mem_iff.mp ((mem_darts _ _).mp hx)) with hx | hx
    · have eq : x = d ∨ x = d.twin := by
        obtain ⟨i,j⟩ := x
        obtain ⟨k,b⟩ := d
        change i = k at hx
        subst i
        cases j <;> cases b <;> simp [Dart.twin]
      rcases eq with eq | eq
      · subst x
        have hy := next_unique nd (x:=d) (y:=y) (z:=r.R.start)
          ⟨_,hl,step⟩ ⟨_,List.mem_cons_self,r.outerCut.next⟩
        subst y
        exact ⟨_,r.vs.mem_iff.mpr List.mem_cons_self,r.atU.next⟩
      · subst x
        have hy := next_unique nd (x:=d.twin) (y:=y) (z:=r.L.start)
          ⟨_,hl,step⟩ ⟨_,List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self),r.innerCut.next⟩
        subst y
        rw [show d.twin.twin = d from by simp [Dart.twin]]
        exact ⟨_,r.vs.mem_iff.mpr (by simp),r.atV.next⟩
    · exact (r.retained hp ((mem_darts x _).mpr hx)).mpr
        (fun _ ⟨_,hm,s⟩ => h _ hm _ _ s) y ⟨_,hl,step⟩

end ConvexOrthogonal.Plane.Removal
