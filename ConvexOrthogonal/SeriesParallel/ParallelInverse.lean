import ConvexOrthogonal.SeriesParallel.ParallelRecords

/-! §4.3, le:25. Reverse direction from the actual parent assignment.
The new face supplies the two inward admissibility tests. The two
exposed sides keep the parent types. All data needed for the state test
are extracted from the parent, including the subdivisions at both poles.
-/
namespace ConvexOrthogonal.Parallel
open Join PartialShape

def firstKind : PairType → PairType
  | .OI => .OI
  | _ => .II

def secondKind : PairType → PairType
  | .IO => .IO
  | _ => .II

@[simp] theorem first_left (t) : (firstKind t).left = t.left := by cases t <;> rfl
@[simp] theorem first_right (t) : (firstKind t).right = .I := by cases t <;> rfl
@[simp] theorem second_left (t) : (secondKind t).left = .I := by cases t <;> rfl
@[simp] theorem second_right (t) : (secondKind t).right = t.right := by cases t <;> rfl

variable {E : Type} {G H : Plane E}
  {ua va ub vb u v : PoleSpec (Dart E)} {s : State u v}

private theorem state_of_ports {p : PartialShape G} {a : PortRecord u} {b : PortRecord v}
    (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b) :
    ∃ x : State u v, p.HasState x ∧ x.portU = a ∧ x.portV = b := by
  let x : State u v := {
    portU := a, portV := b, L := summary p.L, R := summary p.R, kind := p.kind
    realL := ⟨p.L,p.left_ok,rfl⟩, realR := ⟨p.R,p.right_ok,rfl⟩
    balance := by rw [hu.spec.2.2,hv.spec.2.2]; exact p.balance }
  exact ⟨x,⟨rfl,rfl,rfl,hu,hv⟩,rfl,rfl⟩

namespace Cut
variable {c : Cut G H} {z : PartialShape c.graph}

def thetaU (c : Cut G H) (z : PartialShape c.graph) := z.shape.sector c.A.right.start
def thetaV (c : Cut G H) (z : PartialShape c.graph) := z.shape.sector c.B.left.start

theorem facing (c : Cut G H) (z : PartialShape c.graph) :
    (∀ i ∈ c.A.right.darts ++ c.B.left.darts, z.angle i = sectorSize (z.shape.sector i)) ∧
    Closed .I (face (c.A.right.word z.shape) (c.thetaV z) (c.B.left.word z.shape) (c.thetaU z)) := by
  obtain ⟨hm,hf⟩ := z.internal (c.A.right.darts ++ c.B.left.darts) List.mem_cons_self
  have side (w : Side E) :
      z.shape.boundary w.darts = (z.shape.sector w.start).toList ++ w.word z.shape := by
    simp [Side.darts,Side.word,Shape.boundary,Shape.chunk,List.append_assoc]
  have h : Closed .I ((c.thetaU z).toList ++
      path (c.A.right.word z.shape) (c.thetaV z) (c.B.left.word z.shape)) := by
    rw [Shape.boundary_append,side,side] at hf
    change Closed .I _ at hf
    simpa only [thetaU,thetaV,path,List.append_assoc] using hf
  exact ⟨hm,h.rotate⟩

theorem Sides.children (hz : c.Sides z) :
    c.A.Inside z (firstKind z.kind) ∧ c.B.Inside z (secondKind z.kind) := by
  obtain ⟨hm,hf⟩ := c.facing z
  have hn := ((cyclicNoPair_iff _ _).mp hf.2).1
  unfold face path at hn
  have paths := (noPair_append _ _ _).mp ((noPair_append _ _ _).mp hn).1
  have hr := ((noPair_append _ _ _).mp paths.1).1
  have hl := paths.2.1
  constructor
  · refine ⟨List.subset_append_left _ _,fun _ hi => by simp [graph,hi],
      fun _ hi => by simp [graph,hi],?_,?_,?_,?_⟩
    · rw [first_left,← hz.left]; exact z.left_ok
    · rw [first_right]; exact ⟨hr,by simp⟩
    · rw [← hz.left]; exact z.left_measured
    · exact fun _ hi => hm _ (List.mem_append_left _ (List.mem_cons_of_mem _ hi))
  · refine ⟨List.subset_append_right _ _,fun _ hi => by simp [graph,hi],
      fun _ hi => by simp [graph,hi],?_,?_,?_,?_⟩
    · rw [second_left]; exact ⟨hl,by simp⟩
    · rw [second_right,← hz.right]; exact z.right_ok
    · exact fun _ hi => hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    · rw [← hz.right]; exact z.right_measured

variable [DecidableEq E]

theorem backward (hz : c.Sides z) (cov : c.Covers ua va ub vb u v) (hs : z.HasState s) :
    ∃ (p : PartialShape G) (q : PartialShape H) (x : State ua va) (y : State ub vb),
      p.HasState x ∧ q.HasState y ∧ Accepted x y s ∧
      c.graph.cost z.shape = G.cost p.shape + H.cost q.shape ∧
      p.left = c.A.left ∧ p.right = c.A.right ∧ q.left = c.B.left ∧ q.right = c.B.right ∧
      p.shape = z.shape ∧ q.shape = z.shape ∧
      p.left.start ∉ x.portU.block ∧ q.left.start ∉ y.portU.block := by
  obtain ⟨au,rau,av,rav,bu,rbu,bv,rbv⟩ := cov
  obtain ⟨hm,hf⟩ := c.facing z
  have hu := hs.2.2.2.1
  have hv := hs.2.2.2.2
  rw [hz.right,← c.B.startU] at hu
  rw [hz.left,← c.A.startV] at hv
  have tu : z.angle c.A.U.d = sectorSize (c.thetaU z) := by
    rw [c.A.startU]
    exact hm _ (List.mem_append_left _ List.mem_cons_self)
  have tv : z.angle c.B.V.d = sectorSize (c.thetaV z) := by
    rw [c.B.startV]
    exact hm _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨bU,aU,portU,hbu,hau,ibu,iau⟩ := cut_records c.B.U c.A.U bu rbu au rau
    hu List.mem_cons_self tu
  obtain ⟨aV,bV,portV,hav,hbv,iav,ibv⟩ := cut_records c.A.V c.B.V av rav bv rbv
    hv (List.mem_cons_of_mem _ List.mem_cons_self) tv
  let p := Branch.restrict hz.children.1 iau iav
  let q := Branch.restrict hz.children.2 ibu ibv
  obtain ⟨pa,pb⟩ := Branch.restrict_match hz.children.1 iau iav hau hav
  obtain ⟨qa,qb⟩ := Branch.restrict_match hz.children.2 ibu ibv hbu hbv
  obtain ⟨x,hx,xu,xv⟩ := state_of_ports (p := p) pa pb
  obtain ⟨y,hy,yu,yv⟩ := state_of_ports (p := q) qa qb
  refine ⟨p,q,x,y,hx,hy,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · apply (accepted_iff hx hy).mpr
    rw [xu,xv,yu,yv]
    refine ⟨c.thetaU z,c.thetaV z,portU,portV,?_,first_right _,second_left _,?_,?_,?_,hf⟩
    · exact (first_left z.kind).trans (congrArg PairType.left hs.1)
    · exact (second_right z.kind).trans (congrArg PairType.right hs.1)
    · rw [← hs.2.1]
      unfold L
      rw [hz.left]
      rfl
    · rw [← hs.2.2.1]
      unfold R
      rw [hz.right]
      rfl
  · change c.graph.cost z.shape = G.cost z.shape + H.cost z.shape
    simp [Plane.cost,graph]
  · rw [xu,hau]
    exact c.A.outside
  · rw [yu,hbu]
    exact c.B.outside

end Cut
end ConvexOrthogonal.Parallel
