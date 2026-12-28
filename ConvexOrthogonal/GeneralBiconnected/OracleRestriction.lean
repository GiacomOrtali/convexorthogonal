import ConvexOrthogonal.GeneralBiconnected.OracleReadout
import ConvexOrthogonal.SeriesParallel.Restriction
import ConvexOrthogonal.SeriesParallel.ParallelBranch

/-! §5.3, reverse direction for an R-skeleton. A branch is specified
by incidence lists and two blocks of darts, before assigning any
letters to the child. Inherited subpaths retain the admissibility,
three-cap bound and measured sectors of the parent. -/
namespace ConvexOrthogonal.Oracle
open PartialShape
variable {D K E : Type} {G : Plane E} {i : Item E} {t : PathType}
  {p : Side E} {A : Layout D K E} {m : Component D K E}

def Occurs (i : Item E) (p : Side E) (t : PathType) : Prop :=
  (t = i.2.kind.left ∧ List.IsInfix p.darts i.2.left.darts) ∨
  (t = i.2.kind.right ∧ List.IsInfix p.darts i.2.right.darts) ∨
  (t = .I ∧ ∃ xs ∈ i.1.inner, List.IsInfix p.darts xs)

private theorem side_rest {x y : Side E} (h : List.IsInfix x.darts y.darts) :
    x.rest ⊆ y.rest := by
  obtain ⟨m,n,he⟩ := h
  intro d hd
  cases m <;> simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he <;>
    simp [← he.2,hd]

theorem Occurs.read (h : Occurs i p t) (small : Small i) :
    Chain.Bounded 3 t (p.word i.2.shape) ∧ p.measured i.2.shape i.2.angle := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,l,hl,h⟩
  · have sub := Side.in_side (s:=i.2.shape) h
    exact ⟨⟨i.2.left_ok.infix_of sub,fun e => Nat.le_trans (caps_infix_le sub) (small.1 e)⟩,
      fun d hd => i.2.left_measured _ (side_rest h hd)⟩
  · have sub := Side.in_side (s:=i.2.shape) h
    exact ⟨⟨i.2.right_ok.infix_of sub,fun e => Nat.le_trans (caps_infix_le sub) (small.2 e)⟩,
      fun d hd => i.2.right_measured _ (side_rest h hd)⟩
  · obtain ⟨eq,_,ok⟩ := i.2.internal l hl
    have sub := Side.in_boundary (s:=i.2.shape) h
    exact ⟨⟨⟨noPair_infix sub ((cyclicNoPair_iff _ _).mp ok).1,by simp⟩,by simp⟩,
      fun d hd => eq _ (h.subset (List.mem_cons_of_mem _ hd))⟩

namespace Component

def role (A : Layout D K E) : Component D K E → PairType
  | .frozen k => (A.child k).role
  | .chain x => x.role
  | .lens x => x.role

/-- Raw incidence data. Membership in the requested class is
independent of how the edges and sectors of the branch will be set. -/
structure Piece (m : Component D K E) (A : Layout D K E) where
  graph : Plane E
  branch : Parallel.Branch graph
  member : ∀ z : PartialShape graph, z.left = branch.left → z.right = branch.right →
    m.belongs A ⟨graph,z⟩
  regular : graph.RegularBoundary branch.left branch.right
  follows : graph.FollowsRotation
  connected : graph.DartConnected

def Mark {u v : PoleSpec (Dart E)} (c : Parallel.Branch G) (i : Item E)
    (a : PortRecord u) (b : PortRecord v) :=
  a.block = c.U.darts ∧ b.block = c.V.darts ∧
  a.insideSectors = i.2.angles c.U.tail ∧ b.insideSectors = i.2.angles c.V.tail

def marked (m : Component D K E) (A : Layout D K E) (c : Parallel.Branch G)
    (i : Item E) : Prop :=
  match m with
  | .frozen k => Mark c i (A.child k).portU (A.child k).portV
  | .chain x => Mark c i x.portU x.portV
  | .lens x => ∃ a : PortRecord x.u, ∃ b : PortRecord x.v, Mark c i a b ∧
      Lens.Aligned a x.portU ∧ Lens.Aligned b x.portV

namespace Piece
variable {P : Piece m A}

structure Located (P : Piece m A) (i : Item E) : Prop where
  edges : P.graph.edges ⊆ i.1.edges
  vertices : P.branch.others ⊆ i.1.vertices
  inner : P.graph.inner ⊆ i.1.inner
  left : Occurs i P.branch.left (m.role A).left
  right : Occurs i P.branch.right (m.role A).right
  marks : m.marked A P.branch i

variable [DecidableEq E]

private theorem at_ports {u v : PoleSpec (Dart E)} {a : PortRecord u} {b : PortRecord v}
    (h : P.Located i) (small : Small i) (mark : Mark P.branch i a b) :
    ∃ (z : PartialShape P.graph) (s : State u v),
      z.shape = i.2.shape ∧ z.left = P.branch.left ∧ z.right = P.branch.right ∧
      z.kind = m.role A ∧ Small ⟨P.graph,z⟩ ∧ z.HasState s ∧
      s.portU = a ∧ s.portV = b ∧ s.kind = m.role A := by
  obtain ⟨hl,ml⟩ := h.left.read small
  obtain ⟨hr,mr⟩ := h.right.read small
  have inside : P.branch.Inside i.2 (m.role A) :=
    ⟨h.edges,h.vertices,h.inner,hl.1,hr.1,ml,mr⟩
  let z := Parallel.Branch.restrict inside mark.2.2.1 mark.2.2.2
  obtain ⟨hu,hv⟩ := Parallel.Branch.restrict_match inside mark.2.2.1 mark.2.2.2 mark.1 mark.2.1
  let s : State u v := {
    portU := a, portV := b, kind := z.kind
    L := summary z.L, R := summary z.R
    realL := ⟨z.L,z.left_ok,rfl⟩, realR := ⟨z.R,z.right_ok,rfl⟩
    balance := by rw [hu.spec.2.2,hv.spec.2.2]; exact z.balance }
  exact ⟨z,s,rfl,rfl,rfl,rfl,⟨hl.2,hr.2⟩,⟨rfl,rfl,rfl,hu,hv⟩,rfl,rfl,rfl⟩

omit [DecidableEq E] in
private theorem tail {u : PoleSpec (Dart E)} {z : PartialShape G} {a : PortRecord u}
    {d} (ha : z.MatchesAt d a) {b : Series.Branch G} (hb : b.darts = a.block) :
    b.tail.map z.angle = a.insideSectors.map Nat.cast := by
  rw [ha.spec.2.1,← hb,Series.Branch.darts,List.drop_succ_cons,List.drop_zero,
    PartialShape.angles,List.map_map]
  apply List.map_congr_left
  intro x hx
  have := z.sizes x ((Plane.mem_darts _ _).mpr (b.tail_fact hx).1)
  simp only [Function.comp_apply]
  omega

theorem Located.restrict (h : P.Located i) (small : Small i) :
    ∃ z : PartialShape P.graph,
      z.shape = i.2.shape ∧ z.kind = m.role A ∧ Small ⟨P.graph,z⟩ ∧
      m.Installed A ⟨P.graph,z⟩ ∧ m.Uses A ⟨P.graph,z⟩ P.branch := by
  have mk (z : PartialShape P.graph) (hl : z.left = P.branch.left)
      (hr : z.right = P.branch.right) (pos : m.ports A ⟨P.graph,z⟩) :
      m.Installed A ⟨P.graph,z⟩ :=
    ⟨P.member z hl hr,pos,by rw [hl,hr]; exact P.regular,P.follows,P.connected⟩
  have mark := h.marks
  cases m with
  | frozen k =>
    obtain ⟨z,s,e,l,r,o,sml,hs,a,b,t⟩ := at_ports h small mark
    have tu := tail hs.2.2.2.1 (mark.1.symm.trans (congrArg PortRecord.block a.symm))
    have tv := tail hs.2.2.2.2 (mark.2.1.symm.trans (congrArg PortRecord.block b.symm))
    rw [a] at tu
    rw [b] at tv
    refine ⟨z,e,o,sml,mk z l r ⟨s,hs,a,b,t⟩,l.symm,r.symm,?_,?_⟩
    · intro w; cases w
      · exact tv
      · exact tu
    · intro _ _ w; cases w
      · exact mark.2.1.symm
      · exact mark.1.symm
  | chain x =>
    obtain ⟨z,s,e,l,r,o,sml,hs,a,b,t⟩ := at_ports h small mark
    have tu := tail hs.2.2.2.1 (mark.1.symm.trans (congrArg PortRecord.block a.symm))
    have tv := tail hs.2.2.2.2 (mark.2.1.symm.trans (congrArg PortRecord.block b.symm))
    rw [a] at tu
    rw [b] at tv
    refine ⟨z,e,o,sml,mk z l r ⟨s,hs,a,b,t⟩,l.symm,r.symm,?_,by intros; contradiction⟩
    intro w; cases w
    · exact tv
    · exact tu
  | lens x =>
    obtain ⟨a,b,hm,hu,hv⟩ := mark
    obtain ⟨z,s,e,l,r,o,sml,hs,au,bv,t⟩ := at_ports h small hm
    have tu := tail hs.2.2.2.1 (hm.1.symm.trans (congrArg PortRecord.block au.symm))
    have tv := tail hs.2.2.2.2 (hm.2.1.symm.trans (congrArg PortRecord.block bv.symm))
    refine ⟨z,e,o,sml,mk z l r ⟨s,hs,au.symm ▸ hu,bv.symm ▸ hv,t⟩,l.symm,r.symm,
      ?_,by intros; contradiction⟩
    intro w; cases w
    · rw [Component.inner,← x.iv.inside x.hv s.portV x.portV]; exact tv
    · rw [Component.inner,← x.iu.inside x.hu s.portU x.portU]; exact tu

end Piece
end Component
end ConvexOrthogonal.Oracle
