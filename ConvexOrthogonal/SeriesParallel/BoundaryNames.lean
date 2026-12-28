import ConvexOrthogonal.External.BiconnectedBoundaries
import ConvexOrthogonal.SeriesParallel.BoundaryConnectivity

/-! §4.1 le:boundary-faces. Relate the no-cut property on edge
subsets to the version on named vertices of a plane graph. -/
namespace ConvexOrthogonal.Boundary
open Plane.Outer SPQR
variable {E V W : Type} {B : Incidence W E} {ends : E → V × V} {edges : E → Prop}

/-- W names just the vertices incident with retained edges. The
ambient set V can contain vertices outside this graph. -/
structure Names (B : Incidence W E) (ends : E → V × V) (edges : E → Prop) where
  name : W → V
  injective : Function.Injective name
  used : ∀ w, Vertex ends edges (name w)
  mem : ∀ e, e ∈ B.edges ↔ edges e
  base : ∀ e ∈ B.edges, name (B.base (e,false)) = (ends e).1
  tip : ∀ e ∈ B.edges, name (B.base (e,true)) = (ends e).2

namespace Names
variable (n : Names B ends edges)

theorem lift {i : W} {v : V} (a : Adj ends edges (n.name i) v) :
    ∃ j, n.name j = v ∧ B.Adj i j := by
  obtain ⟨e,he,h|h⟩ := a
  · have m := (n.mem e).mpr he
    exact ⟨B.base (e,true),(n.tip e m).trans h.2.symm,(e,false),m,
      n.injective ((n.base e m).trans h.1.symm),rfl⟩
  have m := (n.mem e).mpr he
  exact ⟨B.base (e,false),(n.base e m).trans h.2.symm,(e,true),m,
    n.injective ((n.tip e m).trans h.1.symm),rfl⟩

theorem walk {i : W} {v : V} {keep : V → Prop} {s : Finset W}
    (pass : ∀ w, keep (n.name w) ↔ w ∉ s)
    (h : Reach (Step ends edges keep) (n.name i) v) :
    ∃ j, n.name j = v ∧ Relation.ReflTransGen (B.avoiding s) i j := by
  induction h with
  | start => exact ⟨i,rfl,.refl⟩
  | step _ edge ih =>
    obtain ⟨k,rfl,path⟩ := ih
    obtain ⟨j,rfl,a⟩ := n.lift edge.1
    exact ⟨j,rfl,.tail path ⟨a,(pass k).mp edge.2.1,(pass j).mp edge.2.2⟩⟩

include n in
theorem biconnected [Fintype W] (h : NoCut ends edges) (size : 3 ≤ Fintype.card W) :
    B.Biconnected := by
  classical
  refine ⟨size,?_⟩
  intro s hs i hi j hj
  have chooseKeep : ∃ keep, ConnectedOn ends edges keep ∧ ∀ w, keep (n.name w) ↔ w ∉ s := by
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hs) with p|p
    · obtain rfl := Finset.card_eq_zero.mp p
      exact ⟨_,h.1,by simp⟩
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp p
    exact ⟨_,h.2 (n.name x),by simp [n.injective.eq_iff]⟩
  obtain ⟨keep,k,pass⟩ := chooseKeep
  obtain ⟨w,e,t⟩ := n.walk pass
    (k _ _ (n.used i) (n.used j) ((pass i).mpr hi) ((pass j).mpr hj))
  exact n.injective e ▸ t

end Names
end ConvexOrthogonal.Boundary
