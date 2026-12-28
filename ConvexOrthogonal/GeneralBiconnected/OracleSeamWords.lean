import ConvexOrthogonal.GeneralBiconnected.OracleSeam

/-! §5.3, le:compatible-R-oracle. The incidence substitution retains
each interior face of every child. Concatenation is performed on
actual dart lists, including flat corners, then read as words. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {K E : Type} {G : Plane E} {l r : Side E}

theorem separate (hp : G.Partitions) (cut : G.outer = r.darts ++ l.darts) :
    r.start ≠ l.start ∧ ∀ d ∈ r.rest ++ l.rest ++ G.inner.flatten,
      d ≠ r.start ∧ d ≠ l.start := by
  have nd := hp.walks.symm.nodup (Plane.darts_nodup _ hp.unique)
  rw [List.flatten_cons,cut,Side.darts,Side.darts,List.append_assoc,List.cons_append,
    List.cons_append] at nd
  obtain ⟨nr,tail⟩ := List.nodup_cons.mp nd
  obtain ⟨_,nl,sep⟩ := List.nodup_append.mp tail
  have ne : r.start ≠ l.start := fun e => nr (List.mem_append_right _ (by rw [e]; simp))
  refine ⟨ne,fun d hd => ?_⟩
  rw [List.append_assoc] at hd
  refine ⟨?_,?_⟩
  · rintro rfl
    exact nr ((List.mem_append.mp hd).elim (fun h => List.mem_append_left _ h)
      (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  · rcases List.mem_append.mp hd with h | h
    · exact sep d h _ List.mem_cons_self
    · exact fun eq => (List.nodup_cons.mp nl).1 (eq ▸ h)

variable (S : Seam K E)

theorem edge_of_dart (k : K) {d : Dart E}
    (h : d ∈ (S.item k).1.outer ++ (S.item k).1.inner.flatten) :
    S.owner d.1 = k := by
  apply S.home
  apply (Plane.mem_darts _ _).mp
  apply (S.item k).2.partition.walks.mem_iff.mp
  rwa [List.flatten_cons]

theorem route_owner (x : K × Bank) {d : Dart E} (h : d ∈ (S.route x).darts) :
    S.owner d.1 = x.1 :=
  S.edge_of_dart _ (List.mem_append_left _ (S.route_darts x h))

variable [DecidableEq E]

theorem at_start (x : K × Bank) : S.shape.sector (S.route x).start = S.join x := by
  have own := S.route_owner x (List.mem_cons_self (a := (S.route x).start))
  have ne := (separate (S.item x.1).2.partition (S.item x.1).2.cut).1
  simp only [shape]
  rw [own]
  rcases x with ⟨k,_|_⟩ <;> simp [route,ne]

theorem at_tail (k : K) {d : Dart E} (h : d ∈
    (S.item k).2.right.rest ++ (S.item k).2.left.rest ++ (S.item k).1.inner.flatten) :
    S.owner d.1 = k ∧ S.shape.chunk d = (S.item k).2.shape.chunk d ∧
    S.shape.sector d = (S.item k).2.shape.sector d := by
  have ne := (separate (S.item k).2.partition (S.item k).2.cut).2 d h
  have own : S.owner d.1 = k := by
    apply S.edge_of_dart
    rw [(S.item k).2.cut]
    simp only [Side.darts,List.mem_append,List.mem_cons] at h ⊢
    grind
  have sec : S.shape.sector d = (S.item k).2.shape.sector d := by
    simp only [shape]
    rw [own,ite_eq_right ne.2,ite_eq_right ne.1]
  refine ⟨own,?_,sec⟩
  rw [Shape.chunk,Shape.chunk,sec]
  simp only [Shape.turns,shape]
  rw [own]

theorem along (k : K) {ds : List (Dart E)} (h : ds ⊆
    (S.item k).2.right.rest ++ (S.item k).2.left.rest ++ (S.item k).1.inner.flatten) :
    S.shape.boundary ds = (S.item k).2.shape.boundary ds := by
  unfold Shape.boundary
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun _ hd => (S.at_tail _ (h hd)).2.1))

theorem path_segment (x : K × Bank) : (S.route x).word S.shape = side (S.item x.1) x.2 := by
  have own := S.route_owner x (List.mem_cons_self (a := (S.route x).start))
  have onRest : (S.route x).rest ⊆ (S.item x.1).2.right.rest ++
      (S.item x.1).2.left.rest ++ (S.item x.1).1.inner.flatten := by
    intro d hd
    apply List.mem_append_left
    rcases x with ⟨k,_|_⟩
    · exact List.mem_append_right _ hd
    · exact List.mem_append_left _ hd
  rw [← S.route_word,Side.word,Side.word,S.along _ onRest]
  simp only [Shape.turns,shape]
  rw [own]

theorem one_piece (x : K × Bank) : S.shape.boundary (S.route x).darts = S.piece x := by
  change S.shape.chunk (S.route x).start ++ S.shape.boundary (S.route x).rest = _
  rw [Shape.chunk,List.append_assoc,S.at_start,piece,← S.path_segment]
  rfl

theorem cycle (xs : List (K × Bank)) : S.shape.boundary (S.walk xs) = S.cycleWord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change S.shape.boundary ((S.route x).darts ++ S.walk xs) = S.piece x ++ S.cycleWord xs
    rw [← S.one_piece,← ih]
    exact List.flatMap_append

theorem open_path (x : K × Bank) (xs : List (K × Bank)) :
    (S.path x xs).word S.shape = S.openWord x xs := by
  rw [openWord,← S.path_segment,← S.cycle]
  simp only [Side.word,path,Shape.boundary,List.flatMap_append,List.append_assoc]

theorem unchanged (k : K) {ds} (h : ds ∈ (S.item k).1.inner) :
    Join.Closed .I (S.shape.boundary ds) := by
  rw [S.along k (fun _ hd => List.mem_append_right _ (List.mem_flatten.mpr ⟨_,h,hd⟩))]
  exact ((S.item k).2.internal ds h).2

def edges := S.keys.flatMap (fun k => (S.item k).1.edges)

theorem cost (e : G.edges.Perm S.edges) :
    G.cost S.shape = (S.keys.map (fun k => Item.cost (S.item k))).sum := by
  let f := fun a => (S.shape.bends a).length
  have one (k) : ((S.item k).1.edges.map f).sum = Item.cost (S.item k) := by
    apply congrArg List.sum
    exact List.map_congr_left (fun a h => by simp only [f,shape]; rw [S.home k a h])
  unfold Plane.cost
  have sum {x y : List Nat} (p : x.Perm y) : x.sum = y.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ h k => exact h.trans k
  change (G.edges.map f).sum = _
  rw [sum (e.map f),edges]
  induction S.keys with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,one,ih,List.map_cons,List.sum_cons]

end ConvexOrthogonal.Oracle.Seam
