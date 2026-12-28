import ConvexOrthogonal.GeneralBiconnected.ContextPlane

/-! §4 le:21(b). A skeleton walk with optional extra marked
vertices. The two sides of an open context are tested individually,
so a bridge on both sides is allowed. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {J E : Type} {S : Seam J E} {i j : J × Bank} {d e : Dart E}
    {xs ys : List (J × Bank)} {ds : List (Dart E)}

def MeetsOnce (rows : List (List (J × Bank))) (zs : List (J × Bank)) :=
  ∀ r ∈ rows, ∀ i ∈ r, ∀ j ∈ r, i ∈ zs → j ∈ zs → i = j

namespace Skeleton
variable (T : Skeleton S)

private theorem local_simple (reg : S.Regular) (i : J × Bank) :
    (S.item i.1).1.SimpleFace (S.route i).darts := by
  rcases i with ⟨j,_|_⟩
  · exact (reg j).left.subset (fun _ m => List.mem_cons_of_mem _ m)
  · exact (reg j).right.subset (fun _ m => List.mem_cons_of_mem _ m)

private theorem block_key (m : d ∈ T.block i) : S.owner d.1 = i.1 :=
  S.home i.1 _ ((Plane.mem_darts _ _).mp
    ((T.branchAt i).vertices.mem_iff.mp (List.mem_append_left _ m)))

private theorem key_at {z : J} (v : ds ∈ (S.item z).1.vertices) (m : d ∈ ds) :
    S.owner d.1 = z :=
  S.home z _ ((Plane.mem_darts _ _).mp ((S.item z).2.partition.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,v,m⟩)))

private theorem once_at (f : (S.item i.1).1.SimpleFace ds) (hd : d ∈ T.block i)
    (he : e ∈ T.block i) (a : d ∈ ds) (b : e ∈ ds) : d = e := by
  rw [block,Series.Branch.darts,← (T.branchAt i).block] at hd he
  exact f _ ((T.branchAt i).split.mem_iff.mpr List.mem_cons_self)
    _ (List.perm_append_comm.mem_iff.mp hd) _ (List.perm_append_comm.mem_iff.mp he) a b

private theorem seen (reg : S.Regular) (m : d ∈ T.block i)
    (onFace : d ∈ (xs.map (fun x => (S.route x).start)) ++ S.walk ys) :
    i ∈ xs ++ ys ∧ d = (S.route i).start := by
  obtain ⟨j,hj,g⟩ : ∃ j ∈ xs ++ ys, d ∈ (S.route j).darts := by
    rcases List.mem_append.mp onFace with a | b
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      exact ⟨j,List.mem_append_left _ hj,List.mem_cons_self⟩
    obtain ⟨j,hj,hd⟩ := List.mem_flatMap.mp b
    exact ⟨j,List.mem_append_right _ hj,hd⟩
  have eq := (T.block_key m).symm.trans (S.route_owner j g)
  suffices i = j by
    subst j
    have head : (S.route i).start ∈ T.block i := by
      rw [← T.first]
      exact List.mem_cons_self
    exact ⟨hj,T.once_at (local_simple reg i) m head g List.mem_cons_self⟩
  rcases i with ⟨w,a⟩
  rcases j with ⟨z,b⟩
  change w = z at eq
  subst z
  cases a <;> cases b
  · rfl
  · exact (Boundary.no_right (T.branch w).V (reg w) (S.item w).2.cut
      (T.first (w,.left)) _ g m).elim
  · exact (Boundary.no_left (T.branch w).U (reg w) (S.item w).2.cut
      (T.first (w,.right)) _ g m).elim
  · rfl

private theorem hidden_walk {z : J} (hv : ds ∈ (T.branch z).others) (m : d ∈ ds)
    (onFace : d ∈ xs.map (fun x => (S.route x).start) ++ S.walk ys) :
    ∃ i ∈ ys, d ∈ (S.route i).darts ∧ i.1 = z := by
  obtain ⟨v,nr,nl⟩ := T.hidden hv
  have own := key_at v m
  rcases List.mem_append.mp onFace with a | b
  · obtain ⟨i,_,e⟩ := List.mem_map.mp a
    exact (S.away own (fun h => nr (h ▸ m)) (fun h => nl (h ▸ m)) i e.symm).elim
  obtain ⟨i,hi,di⟩ := List.mem_flatMap.mp b
  exact ⟨i,hi,di,(S.route_owner i di).symm.trans own⟩

theorem marked_walk (reg : S.Regular) (xs ys : List (J × Bank))
    (linear : Distinct ys) (meet : MeetsOnce T.vertices (xs ++ ys)) :
    T.graph.SimpleFace (xs.map (fun x => (S.route x).start) ++ S.walk ys) := by
  intro w hw d hd e he a b
  rcases List.mem_append.mp hw with hv | hv
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,mi,di⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,mj,ej⟩ := List.mem_flatMap.mp he
    obtain ⟨hi,rfl⟩ := T.seen reg di a
    obtain ⟨hj,rfl⟩ := T.seen reg ej b
    rw [meet _ hr _ mi _ mj hi hj]
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hv
  obtain ⟨i,hi,di,iz⟩ := T.hidden_walk hz hd a
  obtain ⟨j,hj,ej,jz⟩ := T.hidden_walk hz he b
  obtain rfl := linear i hi j hj (iz.trans jz.symm)
  subst z
  exact local_simple reg i _ (T.hidden hz).1 _ hd _ he di ej

theorem inside_face (reg : S.Regular) (vertices : ∀ l ∈ T.vertices, Distinct l)
    {z : J} (f : ds ∈ (S.item z).1.inner) : T.graph.SimpleFace ds := by
  have source {d} (m : d ∈ ds) : S.owner d.1 = z :=
    S.edge_of_dart z (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,f,m⟩))
  intro w hw d hd e he a b
  rcases List.mem_append.mp hw with hv | hv
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,mi,di⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,mj,ej⟩ := List.mem_flatMap.mp he
    have iz := (T.block_key di).symm.trans (source a)
    have jz := (T.block_key ej).symm.trans (source b)
    obtain rfl := vertices _ hr i mi j mj (iz.trans jz.symm)
    subst z
    exact T.once_at ((reg _).inner ds f) di ej a b
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp hv
  have v := (T.hidden h).1
  have eq := (key_at v hd).symm.trans (source a)
  subst k
  exact (reg z).inner ds f _ v _ hd _ he a b

end Skeleton
end ConvexOrthogonal.Oracle.Seam
