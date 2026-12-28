import ConvexOrthogonal.GeneralBiconnected.OracleTemplates
import ConvexOrthogonal.GeneralBiconnected.MixedEmbedding

/-! §§5.3 and 5.6. Sufficient conditions for the two-pass solver
stated entirely on the incidence and port data of the program.
The coverage of the skeleton rotations and the construction of
the catalogs from SPQR input remain separate. The validity of the
angular network and the tests on both boundary words are derived
by the oracle proof. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    {H : Plane E} {A : Wire D → Frame E → Prop} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {ts : List (Trial D)} [DecidableEq E]

def Op.Static (a : Op L d u v) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (P : Region E) (B : Frame E → Prop) : Prop :=
  match a with
  | .basic g => g.Wired ∧ P = g.region F ∧ B = g.frames A
  | .rigid _ R =>
    Surface H D d u v P B ∧
    (∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y) ∧
    ∀ q h, ∃ (J : Type) (dec : DecidableEq J),
      let _ := dec
      (R q h).Static J F P

theorem Op.Static.aligned {a : Op L d u v} {P : Region E} {B : Frame E → Prop}
    (h : a.Static H F A P B) : a.Aligned H F A P B := by
  cases a with
  | basic => exact h
  | rigid _ R =>
    obtain ⟨surface,⟨x,y,hu,hv,ne⟩,plans⟩ := h
    refine ⟨surface,?_⟩
    intro q small
    obtain ⟨J,dec,static⟩ := plans q small
    exact static.fits surface.side hu hv ne

namespace Program
variable {I : Program D L}

structure Static (I : Program D L) (H : Plane E) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (ts : List (Trial D)) : Prop where
  poles : ∀ i, Named H (L i).1 (L i).2
  localData : ∀ i, (I i).Static H F A (F i) (A i)
  darts : ts.map Trial.dart = Plane.darts H.edges
  root : ∀ t ∈ ts, (t.root L).At H

namespace Static
variable (h : I.Static H F A ts)

theorem layout (h : I.Static H F A ts) : I.Layout H F A ts :=
  ⟨h.poles,fun i => (h.localData i).aligned,h.darts,h.root⟩

variable [DecidableEq (Direction D.tree)]

theorem optimum (h : I.Static H F A ts) (ns : List N) (all : ∀ n, n ∈ ns)
    (input : Input H) (orders : Orders H A ts)
    (slots : Slots D.tree) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = familyCost (Embeds H) :=
  all_embeddings ns all input h.layout orders slots ok nd full

theorem passes (h : I.Static H F A ts) (ns : List N) (all : ∀ n, n ∈ ns)
    (input : Input H) (orders : Orders H A ts) (root : N) (ds : List (Direction D.tree))
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ slots.size = (up ++ down).length ∧
      slots.size + 2 ≤ 2*ns.length ∧
      I.solve slots (up ++ down) ts = familyCost (Embeds H) :=
  two_passes ns all input h.layout orders root ds nd full

end Static
end Program
end ConvexOrthogonal.SPQR.Mixed
