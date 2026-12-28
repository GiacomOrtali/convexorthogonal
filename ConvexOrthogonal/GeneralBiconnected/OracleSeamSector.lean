import ConvexOrthogonal.GeneralBiconnected.OracleSeamWords

/-! §5.3. Weights of the joined vertex sectors. Old vertices
retain their child equations. At a pole we use the aggregate exterior
angle, leaving the inside sectors unchanged. -/
namespace ConvexOrthogonal.Oracle.Seam
open PartialShape
variable {K E : Type} {G : Plane E} {u v : PoleSpec (Dart E)}

structure Routes (K : Type) where
  l : K × Bank
  ls : List (K × Bank)
  r : K × Bank
  rs : List (K × Bank)

variable (S : Seam K E) (P : Routes K)
def left := S.path P.l P.ls
def right := S.path P.r P.rs

variable [DecidableEq E] (q : State u v)

def angle (d : Dart E) : Int :=
  if d = (S.right P).start then q.portU.alpha
  else if d = (S.left P).start then q.portV.alpha
  else sectorSize (S.shape.sector d)

theorem sizes (d) : 1 ≤ S.angle P q d ∧ S.angle P q d ≤ 4 := by
  have := q.portU.degree_lower
  have := q.portV.degree_lower
  have := q.portU.alpha_le_four
  have := q.portV.alpha_le_four
  have := sectorSize_bounds (S.shape.sector d)
  unfold angle
  split
  · omega
  · split <;> omega

theorem measured (hp : G.Partitions) (cut : G.outer = (S.right P).darts ++ (S.left P).darts)
    {d} (h : d ∈ (S.right P).rest ++ (S.left P).rest ++ G.inner.flatten) :
    S.angle P q d = sectorSize (S.shape.sector d) := by
  have ne := (separate hp cut).2 d h
  rw [angle,ite_eq_right ne.1,ite_eq_right ne.2]

theorem angle_u : S.angle P q (S.right P).start = q.portU.alpha := by simp [angle]

theorem angle_v (hp : G.Partitions)
    (cut : G.outer = (S.right P).darts ++ (S.left P).darts) :
    S.angle P q (S.left P).start = q.portV.alpha := by
  simp [angle,(separate hp cut).1.symm]

omit [DecidableEq E] in
theorem away {k : K} {d : Dart E} (hk : S.owner d.1 = k)
    (nr : d ≠ (S.item k).2.right.start) (nl : d ≠ (S.item k).2.left.start)
    (x : K × Bank) : d ≠ (S.route x).start := by
  intro e
  have own := S.route_owner x (List.mem_cons_self (a := (S.route x).start))
  have eq : k = x.1 := by rw [← hk,e,own]
  rw [eq] at nr nl
  rcases x with ⟨j,_|_⟩
  · exact nl e
  · exact nr e

theorem old_angle (k : K) {d} (mem : d ∈ Plane.darts (S.item k).1.edges)
    (nr : d ≠ (S.item k).2.right.start) (nl : d ≠ (S.item k).2.left.start) :
    S.angle P q d = (S.item k).2.angle d := by
  have own := S.home k _ ((Plane.mem_darts _ _).mp mem)
  have tail : d ∈ (S.item k).2.right.rest ++ (S.item k).2.left.rest ++
        (S.item k).1.inner.flatten := by
    have := (S.item k).2.partition.walks.mem_iff.mpr mem
    rw [List.flatten_cons,(S.item k).2.cut] at this
    simpa [Side.darts,nr,nl] using this
  rw [angle,ite_eq_right (show d ≠ (S.right P).start from S.away own nr nl P.r),
    ite_eq_right (show d ≠ (S.left P).start from S.away own nr nl P.l),
    (S.at_tail _ tail).2.2]
  rcases List.mem_append.mp tail with h | h
  · rcases List.mem_append.mp h with h | h
    · exact ((S.item k).2.right_measured d h).symm
    · exact ((S.item k).2.left_measured d h).symm
  · obtain ⟨ds,hds,hd⟩ := List.mem_flatten.mp h
    exact (((S.item k).2.internal ds hds).1 _ hd).symm

theorem old_vertex (k : K) {ds} (h : ds ∈ (S.item k).1.vertices)
    (nr : (S.item k).2.right.start ∉ ds) (nl : (S.item k).2.left.start ∉ ds) :
    (ds.map (S.angle P q)).sum = 4 := by
  have eq : ds.map (S.angle P q) = ds.map (S.item k).2.angle := by
    apply List.map_congr_left
    intro d hd
    exact S.old_angle P q k ((S.item k).2.partition.vertices.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,h,hd⟩)) (fun e => nr (e ▸ hd)) (fun e => nl (e ▸ hd))
  rw [eq,(S.item k).2.sectors ds h]

def Inside {p : PoleSpec (Dart E)} (a : PortRecord p) :=
  a.insideSectors = (a.block.drop 1).map (fun d => (S.angle P q d).toNat)

theorem pole_sum {p : PoleSpec (Dart E)} (a : PortRecord p) {d}
    (ho : a.block.head? = some d) (hi : S.Inside P q a)
    (he : S.angle P q d = a.alpha) : (a.block.map (S.angle P q)).sum = 4 := by
  have cast (ds : List (Dart E)) :
      ((ds.map (fun d => (S.angle P q d).toNat)).sum : Int) = (ds.map (S.angle P q)).sum := by
    induction ds with
    | nil => rfl
    | cons x ds ih =>
      rw [List.map_cons,List.sum_cons,Int.natCast_add,List.map_cons,List.sum_cons,ih]
      have := S.sizes P q x
      omega
  obtain ⟨ds,eq⟩ := List.head?_eq_some_iff.mp ho
  have total := a.inside_add_alpha
  rw [Inside,eq,List.drop_succ_cons,List.drop_zero] at hi
  rw [eq,List.map_cons,List.sum_cons,he,← cast ds,← hi]
  omega

end ConvexOrthogonal.Oracle.Seam
