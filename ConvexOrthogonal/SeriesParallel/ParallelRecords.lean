import ConvexOrthogonal.SeriesParallel.ParallelBranch

/-!
# §4.3, le:25. Cutting the two child records out of a parent record

The cut is forced by the first dart on the exposed side. Sector
subdivisions within the outside block are copied exactly, including the
closing sector. No existence of compatible child records is assumed.
-/
namespace ConvexOrthogonal.Parallel
open PortRecord PartialShape
variable {E : Type} {G H K : Plane E} {ua ub u : PoleSpec (Dart E)}
  {z : PartialShape K} {c : PortRecord u} {d : Dart E} {l : List (Dart E)}

private theorem exact_block (h : z.MatchesAt d c) (hv : d :: l ∈ K.vertices) :
    c.block = d :: l := by
  obtain ⟨head,m,n,hm,eq⟩ := h.spec.1
  have hn := z.partition.vertices.symm.nodup (Plane.darts_nodup _ z.partition.unique)
  have he : m ++ n = d :: l ∧ (d :: l).Nodup := by
    obtain ⟨i,j,hij⟩ := List.mem_iff_append.mp hv
    rw [hij] at hn hm
    have nd := List.perm_middle.flatten.nodup hn
    rw [List.flatten_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hm) with e | e
    · exact ⟨e,nd.1⟩
    have mem : d ∈ m ++ n := List.perm_append_comm.mem_iff.mp
      (eq.symm ▸ (List.mem_of_mem_head? head) : d ∈ n ++ m)
    exact False.elim (nd.2.2 d List.mem_cons_self d (List.mem_flatten.mpr ⟨_,e,mem⟩) rfl)
  rw [← eq] at head ⊢
  cases n with
  | nil => simpa using he.1
  | cons x n =>
    have ex : x = d := Option.some.inj head
    subst x
    have split := Route.split_unique (a := []) he.2 he.1.symm
    rw [← split.1, List.append_nil,split.2]

theorem cut_records (A : Series.Branch G) (B : Series.Branch H)
    (pa : A.darts.Perm ua.inside) (ra : (B.darts ++ u.outside).Perm ua.outside)
    (pb : B.darts.Perm ub.inside) (rb : (A.darts ++ u.outside).Perm ub.outside)
    (hc : z.MatchesAt A.d c) (hv : A.darts ++ B.darts ∈ K.vertices)
    {t : Option Letter} (ht : z.angle B.d = sectorSize t) :
    ∃ (a : PortRecord ua) (b : PortRecord ub), a.Parallel b c t ∧
      a.block = A.darts ∧ b.block = B.darts ∧
      a.insideSectors = z.angles A.tail ∧ b.insideSectors = z.angles B.tail := by
  have block : c.block = A.darts ++ B.darts := exact_block hc hv
  let x := z.angles A.tail ++ [ticks t]
  let y := z.angles B.tail ++ c.outsideSectors
  have sector : c.sectors = x ++ y := by
    have es : c.sectors = c.insideSectors ++ c.outsideSectors :=
      (List.take_append_drop _ _).symm
    rw [es,hc.spec.2.1,block]
    simp [Series.Branch.darts,angles,x,y,ticks,ht,List.append_assoc]
  have restA := (c.rest_perm.append_left B.darts).trans ra
  have restB := List.perm_append_comm.trans ((c.rest_perm.append_left A.darts).trans rb)
  let a : PortRecord ua := {
    block := A.darts, rest := B.darts ++ c.rest, sectors := c.sectors
    block_perm := pa, rest_perm := restA
    sizes := by rw [c.sizes,block,List.append_assoc]
    positive := c.positive, total := c.total }
  let b : PortRecord ub := {
    block := B.darts, rest := c.rest ++ A.darts, sectors := y ++ x
    block_perm := pb, rest_perm := restB
    sizes := by
      have hh := c.sizes
      rw [block,sector] at hh
      simp only [List.length_append] at hh ⊢
      omega
    positive := fun n hn => c.positive n (by rw [sector]; exact List.perm_append_comm.mem_iff.mp hn)
    total := by rw [List.sum_append,Nat.add_comm,← List.sum_append,← sector,c.total] }
  have insideA : a.insideSectors = z.angles A.tail := by
    change c.sectors.take (A.darts.length - 1) = _
    rw [sector]
    unfold x
    rw [List.append_assoc]
    exact List.take_left' (by simp [Series.Branch.darts,angles])
  have insideB : b.insideSectors = z.angles B.tail := by
    change (y ++ x).take (B.darts.length - 1) = _
    unfold y
    rw [List.append_assoc]
    exact List.take_left' (by simp [Series.Branch.darts,angles])
  refine ⟨a,b,⟨block,rfl,rfl,rfl,?_,?_⟩,rfl,rfl,insideA,insideB⟩
  · rw [insideA,insideB]
    exact sector
  · rw [insideA,insideB]

end ConvexOrthogonal.Parallel
