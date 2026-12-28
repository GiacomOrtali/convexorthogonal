import ConvexOrthogonal.GeneralBiconnected.RigidSchemes
import ConvexOrthogonal.GeneralBiconnected.MixedEmbedding

/-! §5.6. Specialization to programs whose R instructions actually
run the two mirror scans on the given orders. The local argument
uses only the identities of the child regions, with equivalences of
marked embeddings on the portions using lenses. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Plane Plane.Removal Table Direction
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {ts : List (Trial D)} [DecidableEq E]

def Op.Generated (a : Op L d u v) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (P : Region E) (B : Frame E → Prop) : Prop :=
  match a with
  | .basic g => g.Wired ∧ P = g.region F ∧ B = g.frames A
  | .rigid _ R =>
    (∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y) ∧
    ∃ (J : Type) (dec : DecidableEq J) (S : RFamily D d J),
      let _ := dec
      S.Wired H L u v ∧ P = S.region F ∧ B = S.frames A ∧ ∀ q h,
        ∃ M : Schemes J L d q, M.Rotations S F ∧ R q h = M.batch.catalog

theorem Op.Generated.step {a : Op L d u v} {P : Region E} {B : Frame E → Prop}
    (h : a.Generated H F A P B) (hp : H.Partitions)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    a.Aligned H F A P B ∧ Surface H D d u v P B := by
  cases a with
  | basic g =>
    obtain ⟨wired,rfl,rfl⟩ := h
    exact ⟨⟨wired,rfl,rfl⟩,g.surface wired hp poles uv ih⟩
  | rigid _ R =>
    obtain ⟨⟨x,y,hu,hv,ne⟩,J,dec,S,wire,rfl,rfl,cover⟩ := h
    have plane := wire.surface ih
    refine ⟨⟨plane,?_⟩,plane⟩
    intro q small
    obtain ⟨M,ok,eq⟩ := cover q small
    rw [eq]
    exact ok.catalog.fits plane.side hu hv ne

namespace Program
variable {I : Program D L}

structure Generated (I : Program D L) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (I i).Generated H F A (F i) (A i)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Generated

variable (h : I.Generated H F A ts) (input : Input H)
include h input

theorem invariant (ns : List N) (all : ∀ n, n ∈ ns) (i : Wire D) :
    (I i).Aligned H F A (F i) (A i) ∧ Situated H L F A i := by
  apply (h.localData i).step input.part h.poles (h.poles i)
  intro j hj
  exact (invariant ns all j).2
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

theorem layout (ns : List N) (all : ∀ n, n ∈ ns) : I.Layout H F A ts :=
  ⟨h.poles,fun i => (h.invariant input ns all i).1,h.darts,h.root⟩

variable [DecidableEq (Direction D.tree)]

theorem optimum (ns : List N) (all : ∀ n, n ∈ ns)
    (orders : Orders H A ts) (slots : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = familyCost (Embeds H) :=
  all_embeddings ns all input (h.layout input ns all) orders slots ok nd full

theorem passes (ns : List N) (all : ∀ n, n ∈ ns) (orders : Orders H A ts)
    (root : N) (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ slots.size = (up ++ down).length ∧
      slots.size + 2 ≤ 2*ns.length ∧
      I.solve slots (up ++ down) ts = familyCost (Embeds H) :=
  two_passes ns all input (h.layout input ns all) orders root ds nd full

end Generated
end Program
end ConvexOrthogonal.SPQR.Mixed
