import ConvexOrthogonal.GeneralBiconnected.MixedCuts
import ConvexOrthogonal.GeneralBiconnected.MixedClosure

/-! §5.6 th:general-variable-embedding. Optimality for all plane
embeddings. Remaining local obligations concern rigid skeletons:
generating their arrangements, cutting and assembling them, and
realizing their frames. The rotation theorem only needs vertex orders. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {ts : List (Trial D)}

def Op.Aligned (a : Op L d u v) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (P : Region E) (B : Frame E → Prop) : Prop :=
  match a with
  | .basic g => g.Wired ∧ P = g.region F ∧ B = g.frames A
  | .rigid _ R => Surface H D d u v P B ∧ ∀ q h, (R q h).Fits F P

theorem Op.aligned {a : Op L d u v} {P : Region E} {B : Frame E → Prop}
    (h : a.Aligned H F A P B) (hp : H.Partitions) (poles : ∀ i, Named H (L i).1 (L i).2)
    (uv : Named H u v) (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    a.Valid F P ∧ Surface H D d u v P B := by
  cases a with
  | basic g =>
    simp only [Aligned] at h
    obtain ⟨w,rfl,rfl⟩ := h
    exact ⟨rfl,g.surface w hp poles uv ih⟩
  | rigid k R =>
    simp only [Aligned] at h
    exact ⟨⟨h.1.side,h.2⟩,h.1⟩

namespace Program
variable {I : Program D L}

structure Layout (I : Program D L) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (I i).Aligned H F A (F i) (A i)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

def Orders (H : Plane E) (A : Wire D → Frame E → Prop) (ts : List (Trial D)) :=
  ∀ t ∈ ts, t.Orders H A

variable (ns : List N) (all : ∀ n, n ∈ ns) (input : Input H) (lay : I.Layout H F A ts)
include input lay

theorem surface (ns : List N) (all : ∀ n, n ∈ ns) (i : Wire D) : (I i).Valid F (F i) ∧ Situated H L F A i := by
  apply Op.aligned (lay.localData i) input.part lay.poles (lay.poles i)
  intro j hj
  exact (surface ns all j).2
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

include ns all

theorem covered (orders : Orders H A ts) :
    I.Valid F ∧ Coverage L F (Embeds H) H ts :=
  ⟨fun i => (surface input lay ns all i).1,lay.darts,lay.root,
    fun t ht => Trial.cuts input (surface input lay ns all t.wire).2 (lay.root _ ht) (orders _ ht)⟩

variable [DecidableEq (Direction D.tree)] [DecidableEq E] (orders : Orders H A ts)
include orders

theorem all_embeddings (slots : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = familyCost (Embeds H) := by
  obtain ⟨valid,cover⟩ := covered ns all input lay orders
  exact I.solve_correct slots ns all input.family valid cover ok nd full

theorem two_passes (root : N) (ds : List (Direction D.tree))
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ slots.size = (up ++ down).length ∧
      slots.size + 2 ≤ 2*ns.length ∧
      I.solve slots (up ++ down) ts = familyCost (Embeds H) := by
  obtain ⟨slots,size⟩ := Slots.exists_numbering ds full
  obtain ⟨up,down,perm,a,b,hp⟩ := Direction.two_passes root ns all ds
  exact ⟨slots,up,down,perm,a,b,size.trans perm.length_eq.symm,
    by rw [size]; exact Direction.number_of_writes root ns all ds nd,
    all_embeddings ns all input lay orders slots hp (perm.symm.nodup nd)
      (fun i => perm.mem_iff.mpr (full i))⟩

end Program
end ConvexOrthogonal.SPQR.Mixed
