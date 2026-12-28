import ConvexOrthogonal.GeneralBiconnected.OraclePositions

/-!
# §5.3. Construct the incidence indices of a compiled R-oracle

Frozen blocks introduce constants only. All other row positions correspond
bijectively to the retained sectors in the vertex partition.
-/
namespace ConvexOrthogonal
open Common

namespace Common.Choice
variable {D : Type} {G : Choice D}

/-- Keep the positions of rows as well as their contents, so equal
constant rows remain distinguishable in later queries. -/
def Ordered (I : G.Indices) : Prop :=
  ∀ q, (I.rule q,(I.boundary q).map I.slot) = G.rows.get q

theorem Partitions.ordered (h : G.Partitions) : ∃ I : G.Indices, Ordered I := by
  classical
  let ds := G.rows.flatMap Prod.snd
  have unique := left_unique (h.rows.nodup_iff.mpr (h.vertices.filter _))
  obtain ⟨boundary,fname,fnd,fmem,fone⟩ :=
    named_blocks G.rows Prod.snd ds.get (List.nodup_finRange _) (List.map_get_finRange ds)
  have faceOf (c : G.CornerIx) : ∃ q, c ∈ boundary q :=
    (fmem c).mp (List.mem_finRange c)
  choose face belongs using faceOf
  have on_face (c q) : c ∈ boundary q ↔ face c = q :=
    ⟨fun hm => fone _ _ _ (belongs c) hm,fun eq => eq ▸ belongs c⟩
  obtain ⟨next,same,order⟩ := Indexing.cycle boundary face fnd on_face
  obtain ⟨vs,vnd,ve⟩ := h.vertex_names
  obtain ⟨corners,vname,cnd,vmem,vone⟩ := named_blocks G.vertices
    (fun l => (l.filter G.included).map Sum.inl) ds.get vnd ve
  let owner (c : G.CornerIx) : Option G.VertexIx :=
    if hc : c ∈ vs then some ((vmem c).mp hc).choose else none
  obtain ⟨paid,pnd,pe⟩ := h.paid_names
  refine ⟨⟨ds.get,unique,owner,?_,face,fun q => (G.rows.get q).1,G.vertices.get,
    corners,boundary,next,paid,cnd,fnd,pnd,?_,on_face,fun _ => List.mem_iff_get,?_,
    vname,pe,same,order⟩,?_⟩
  · intro c
    unfold owner
    split
    next hc =>
      have mem := List.mem_map_of_mem (f := ds.get) hc
      rw [ve] at mem
      obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp mem
      obtain ⟨d,_,eq⟩ := List.mem_map.mp hl
      rw [← eq]
      simp
    next hc =>
      cases eq : ds.get c with
      | inr z => simp
      | inl d =>
        have hd : d ∈ G.labelled := List.mem_filterMap.mpr ⟨_,ds.get_mem c,by rw [eq]; rfl⟩
        have hm : Sum.inl d ∈ vs.map ds.get := by
          rw [ve]
          obtain ⟨hm,hk⟩ := List.mem_filter.mp (h.rows.mem_iff.mp hd)
          obtain ⟨l,hl,hd⟩ := List.mem_flatten.mp hm
          exact List.mem_flatMap.mpr ⟨_,hl,List.mem_map_of_mem (List.mem_filter.mpr ⟨hd,hk⟩)⟩
        obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
        exact False.elim (hc (unique i c d he eq ▸ hi))
  · intro c v
    unfold owner
    split
    next hc =>
      have hv := ((vmem c).mp hc).choose_spec
      exact ⟨fun hm => congrArg some (vone _ _ _ hv hm),
        fun eq => Option.some.inj eq ▸ hv⟩
    next hc =>
      exact ⟨fun hm => False.elim (hc ((vmem c).mpr ⟨_,hm⟩)),fun eq => by contradiction⟩
  · intro l
    simp only [fname,Prod.mk.eta]
    exact List.mem_iff_get
  · intro q
    exact Prod.ext rfl (fname q)

theorem Partitions.hasIndex (h : G.Partitions) : Nonempty G.Indices :=
  ⟨h.ordered.choose⟩

end Common.Choice

namespace Oracle.Layout
variable {D K E : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E} {q : State u v}

private theorem kept (W : Words K) (l : List (Atom D K)) :
    (l.flatMap (block W)).filterMap Sum.getLeft? = l.filterMap Sum.getLeft? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih]
    rcases a with d | ⟨k,b⟩
    · simp [block]
    · have eq (z : Entries) :
          (z.map (Sum.inr : Option Letter → Slot D)).filterMap Sum.getLeft? = [] := by
        induction z <;> simp_all
      rw [block,eq]
      rfl

private theorem rows_kept (W : Words K) (ls : List (Row D K)) :
    ((ls.map (compile W)).flatMap Prod.snd).filterMap Sum.getLeft? =
      (ls.flatMap Prod.snd).filterMap Sum.getLeft? := by
  induction ls with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,List.filterMap_append,ih,List.flatMap_cons,
      List.filterMap_append,compile,kept]

private theorem retained (A : Layout D K E) :
    A.inventory.filterMap Sum.getLeft? =
      A.vertices.flatten.filter (fun d => (A.prescription d).corner.isSome) := by
  have left (l : List D) : (l.map (Sum.inl : D → Atom D K)).filterMap Sum.getLeft? = l := by
    induction l <;> simp_all
  have right (ks : List K) :
      (ks.flatMap (fun k => [Sum.inr (k,Bank.left),Sum.inr (k,Bank.right)] :
        K → List (Atom D K))).filterMap Sum.getLeft? = [] := by
    induction ks <;> simp_all
  rw [inventory,List.filterMap_append,left,right,List.append_nil]

private theorem distinct_fees (h : A.Indexed q) :
    (A.paid.flatMap (fun z => [z.1,z.2])).Nodup := by
  obtain ⟨localNd,sep⟩ := List.nodup_flatten.mp h.vertices
  apply List.nodup_flatMap.mpr
  refine ⟨fun z hz => localNd _ (h.charged z hz).1,?_⟩
  apply List.pairwise_iff_get.mpr
  intro i j hij
  obtain ⟨r,hr⟩ := List.mem_iff_get.mp (h.charged _ (A.paid.get_mem i)).1
  obtain ⟨s,hs⟩ := List.mem_iff_get.mp (h.charged _ (A.paid.get_mem j)).1
  have ne : r ≠ s := by
    intro eq
    rw [eq,hs] at hr
    have eq := List.cons.inj hr
    have w := Prod.ext eq.1 (List.cons.inj eq.2).1
    exact hij.ne (h.paid.injective_get w.symm)
  have alone := List.pairwise_iff_get.mp sep
  change List.Disjoint [_,_] [_,_]
  rw [← hr,← hs]
  exact (lt_or_gt_of_ne ne).elim (fun e => alone _ _ e) (fun e => (alone _ _ e).symm)

theorem Indexed.partitions (h : A.Indexed q)
    (paid : ∀ z ∈ A.paid, (A.prescription z.1).corner ≠ none ∧ (A.prescription z.2).corner ≠ none)
    (s : Requests A.child) (n : K → Nat) : (A.network q s n).Partitions := by
  have rows : (A.network q s n).labelled.Perm
      (A.vertices.flatten.filter (fun d => (A.prescription d).corner.isSome)) := by
    unfold Choice.labelled
    change (((A.rows q).map (compile (fixed A.child s))).flatMap Prod.snd).filterMap _ |>.Perm _
    rw [rows_kept,← retained A]
    exact h.corners.filterMap _
  refine ⟨h.vertices,rows,distinct_fees h,?_⟩
  intro d hd
  obtain ⟨z,hz,hd⟩ := List.mem_flatMap.mp hd
  apply rows.mem_iff.mpr
  refine List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨_,(h.charged z hz).1,hd⟩,?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl
  · exact Option.isSome_iff_ne_none.mpr (paid _ hz).1
  · exact Option.isSome_iff_ne_none.mpr (paid _ hz).2

end Oracle.Layout
end ConvexOrthogonal
