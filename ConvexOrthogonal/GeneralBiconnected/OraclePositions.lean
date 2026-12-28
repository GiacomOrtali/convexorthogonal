import ConvexOrthogonal.GeneralBiconnected.OracleIndex
import ConvexOrthogonal.Preliminaries.Indexing

/-!
# §5.3. Indexing repeated constants

The positions in a concatenation can be partitioned into its blocks
without requiring that the labels of different positions be distinct.
The uniqueness needed for angular arcs holds on the left summand only.
-/
namespace ConvexOrthogonal.Common.Choice
variable {A C D R : Type}

private theorem split_names (rs : List R) (row : R → List A) {cs : List C} (name : C → A)
    (eq : cs.map name = rs.flatMap row) :
    ∃ ls : List (List C), ls.flatten = cs ∧ ls.map (List.map name) = rs.map row := by
  induction rs generalizing cs with
  | nil =>
    have n : cs = [] := List.map_eq_nil_iff.mp eq
    exact ⟨[],n.symm,rfl⟩
  | cons r rs ih =>
    have first : (cs.take (row r).length).map name = row r := by
      rw [List.map_take,eq,List.flatMap_cons,List.take_left]
    have rest : (cs.drop (row r).length).map name = rs.flatMap row := by
      rw [List.map_drop,eq,List.flatMap_cons,List.drop_left]
    obtain ⟨ls,hl,hm⟩ := ih rest
    exact ⟨cs.take (row r).length :: ls, by simp [hl],by simp [first,hm]⟩

theorem named_blocks (rs : List R) (row : R → List A) {cs : List C} (name : C → A)
    (nd : cs.Nodup) (eq : cs.map name = rs.flatMap row) :
    ∃ b : Fin rs.length → List C, (∀ i, (b i).map name = row (rs.get i)) ∧
      (∀ i, (b i).Nodup) ∧ (∀ c, c ∈ cs ↔ ∃ i, c ∈ b i) ∧
      ∀ c i j, c ∈ b i → c ∈ b j → i = j := by
  obtain ⟨ls,flat,names⟩ := split_names rs row name eq
  have size : ls.length = rs.length := by simpa using congrArg List.length names
  rw [← flat] at nd
  obtain ⟨each,pair⟩ := List.nodup_flatten.mp nd
  let j := Fin.cast size.symm
  refine ⟨fun i => ls.get (j i),?_,fun i => each _ (ls.get_mem _),?_,?_⟩
  · intro i
    have he := congrArg (fun l => l[i.val]?) names
    have hi : i.val < ls.length := by rw [size]; exact i.isLt
    simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,j]
      using he
  · intro c
    rw [← flat,List.mem_flatten]
    constructor
    · rintro ⟨l,hl,hc⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨Fin.cast size i,hc⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,ls.get_mem _,hi⟩
  · intro c x y hx hy
    have disjoint := List.pairwise_iff_get.mp pair
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (List.disjoint_left.mp (disjoint (j x) (j y) h) hx hy)
    · exact h
    · exact False.elim (List.disjoint_left.mp (disjoint (j y) (j x) h) hy hx)

theorem left_unique {ds : List (Slot D)} (h : (ds.filterMap Sum.getLeft?).Nodup)
    (i j : Fin ds.length) (d : D)
    (hi : ds.get i = .inl d) (hj : ds.get j = .inl d) : i = j := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons s ds ih =>
    have nd : (ds.filterMap Sum.getLeft?).Nodup := by
      cases s <;> simp [List.filterMap_cons] at h <;> tauto
    have out (eq : s = .inl d) (k : Fin ds.length) (hk : ds.get k = .inl d) : False := by
      subst s
      have no : d ∉ ds.filterMap Sum.getLeft? := (List.nodup_cons.mp h).1
      exact no (List.mem_filterMap.mpr ⟨_,ds.get_mem k,by rw [hk]; rfl⟩)
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim (out hi _ hj)
    · exact False.elim (out hj _ hi)
    · exact congrArg Fin.succ (ih nd _ _ hi hj)

variable {G : Choice D}

theorem Partitions.vertex_names (h : G.Partitions) :
    ∃ vs : List G.CornerIx, vs.Nodup ∧ vs.map (G.rows.flatMap Prod.snd).get =
      G.vertices.flatMap (fun l => (l.filter G.included).map Sum.inl) := by
  let ds := G.rows.flatMap Prod.snd
  let names := (G.vertices.flatten.filter G.included).map (Sum.inl : D → Slot D)
  have mem (x) (hx : x ∈ names) : x ∈ ds := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy,eq⟩ := List.mem_filterMap.mp (h.rows.mem_iff.mpr hd)
    cases y <;> simp at eq
    subst d
    exact hy
  obtain ⟨vs,hv⟩ := Indexing.positions _ mem
  refine ⟨vs,?_,?_⟩
  · apply List.Nodup.of_map ds.get
    rw [hv]
    exact (h.vertices.filter _).map Sum.inl_injective
  · rw [hv]
    unfold names
    induction G.vertices with
    | nil => rfl
    | cons l ls ih =>
      rw [List.flatten_cons,List.filter_append,List.map_append,List.flatMap_cons,ih]

theorem Partitions.paid_names (h : G.Partitions) :
    ∃ ps : List G.CornerIx, ps.Nodup ∧ ps.map (G.rows.flatMap Prod.snd).get =
      G.charges.map Sum.inl := by
  let ds := G.rows.flatMap Prod.snd
  have mem (x) (hx : x ∈ G.charges.map (Sum.inl : D → Slot D)) : x ∈ ds := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy,eq⟩ := List.mem_filterMap.mp (h.charged d hd)
    cases y <;> simp at eq
    subst d
    exact hy
  obtain ⟨ps,hp⟩ := Indexing.positions _ mem
  refine ⟨ps,?_,hp⟩
  apply List.Nodup.of_map ds.get
  rw [hp]
  exact h.paid.map Sum.inl_injective

end ConvexOrthogonal.Common.Choice
