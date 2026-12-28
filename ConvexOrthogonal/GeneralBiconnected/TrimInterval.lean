import ConvexOrthogonal.GeneralBiconnected.TrimOrders
import ConvexOrthogonal.GeneralBiconnected.CutSums

/-! §§2,4.1 le:22. After the refinement specified after de:5 a
proper S-interval made of children of an expansion is a nonempty
subset of the two remaining sides of a triangle. We prove the
restriction for the union of precisely the selected edge sets. -/
namespace ConvexOrthogonal.SPQR
open PartialShape
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {L : Ports D} {a b : PoleSpec (Dart E)}

theorem LocalOrder.series_pair (p : LocalOrder J L d a b) (s : D.kind d.src = .S) :
    Nonempty (PairIn D d) := by
  cases p with
  | rigid m => have h := m.front.rigid; simp [s] at h
  | basic g =>
    cases g with
    | edge x h _ _ =>
      have key := D.q_kind x.1
      rw [h,s] at key
      contradiction
    | series _ q _ => exact ⟨q⟩
    | both k _ _ | six k _ _ => simp [s] at k

theorem LocalOrder.interval (p : LocalOrder J L d a b) (s : D.kind d.src = .S)
    (I : Direction D.tree → Prop) (ne : ∃ t, I t) (sub : ∀ t, I t → d.Child t) :
    ∃ j, Relation.ReflTransGen Direction.Child d j ∧
      ∀ e, SideOf D j e ↔ ∃ z, I z ∧ SideOf D z e := by
  obtain ⟨q⟩ := p.series_pair s
  by_cases whole : ∀ t, d.Child t → I t
  · refine ⟨d,.refl,fun e => ?_⟩
    rw [split_side (by simp [s])]
    exact ⟨by rintro ⟨z,h,k⟩; exact ⟨z,whole z h,k⟩,
      by rintro ⟨z,h,k⟩; exact ⟨z,sub z h,k⟩⟩
  obtain ⟨t,m⟩ := ne
  have unique (z) (mz : I z) : z = t := by
    by_contra diff
    apply whole
    intro w hw
    rcases q.all _ (sub t m) with rfl | rfl <;>
      rcases q.all _ (sub z mz) with rfl | rfl <;>
      rcases q.all _ hw with rfl | rfl <;> first | assumption | exact (diff rfl).elim
  exact ⟨t,.single (sub _ m),fun e => ⟨fun h => ⟨t,m,h⟩,by
    rintro ⟨z,h,g⟩; rwa [unique z h] at g⟩⟩

namespace Rotations
variable {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports} {ns : List N}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))

theorem exact_edges {w : Wire D} {x : Item E}
    (mem : (Region.pertinent (underlying inc ns all w)).items x) (e : E) :
    e ∈ x.1.edges ↔ SideOf D w.1 e := by
  let s := situated c.input c.all_named inc ns all w
  obtain ⟨l,r,g⟩ := Classical.choose_spec (specimen_exists s)
  obtain ⟨_,own,tracks⟩ := s.side.edges
  exact mem.1.1.mem_iff.trans (((tracks _ _ _ g).1.mem_iff).trans (own.2 e))

theorem le_22_interval {r : Wire D}
    (orders : External.PertinentOrders (underlying inc ns all r) R ns all r)
    {G : Plane E} (p : PartialShape G)
    (parent : Region.pertinent (underlying inc ns all r) G p.left p.right)
    (u : AtPole G p.right.start (c.ports r).1) (v : AtPole G p.left.start (c.ports r).2)
    (s : D.kind r.1.src = .S) (I : Direction D.tree → Prop)
    (ne : ∃ t, I t) (sub : ∀ t, I t → r.1.Child t) :
    ∃ (w : Wire D) (x : Item E),
      (∀ e, e ∈ x.1.edges ↔ ∃ z, I z ∧ SideOf D z e) ∧
      (Region.pertinent (underlying inc ns all w)).items x ∧
      AtPole x.1 x.2.right.start (c.ports w).1 ∧ AtPole x.1 x.2.left.start (c.ports w).2 ∧
      Inherits ⟨G,p⟩ x ∧ Subword ⟨G,p⟩ x.2.L x.2.kind.left ∧
      Subword ⟨G,p⟩ x.2.R x.2.kind.right := by
  obtain ⟨j,path,edges⟩ := (R r).interval s I ne sub
  obtain ⟨w,x,rfl,mem,mu,mv,h,l,t,_⟩ := le_22_regular inc orders p parent u v path
  exact ⟨w,x,fun e => (exact_edges inc mem e).trans (edges e),mem,mu,mv,h,l,t⟩

end Rotations
end ConvexOrthogonal.SPQR
