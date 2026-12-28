import ConvexOrthogonal.GeneralBiconnected.RigidKinds
import ConvexOrthogonal.GeneralBiconnected.RigidLensLoad

/-! §§5.2–5.3. Prepare the input for every exceptional set at once.
The local alternative for each child stores a chain or an unpriced
quadrilateral. A frozen child later bypasses this alternative. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {H : Plane E}

namespace RStep

def owner (R : RStep D d J) (marks : Direction D.tree → E → Bool) (e : E) : J :=
  (R.order.keys.find? (fun j => marks (R.wire j).1 e)).getD R.order.paths.l.1

theorem owns_marked (R : RStep D d J) {marks : Direction D.tree → E → Bool}
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (j : J) (e : E) (m : D.expansion (R.wire j).1.src (R.wire j).1.dst e) :
    R.owner marks e = j := by
  unfold owner
  cases h : R.order.keys.find? (fun i => marks (R.wire i).1 e) with
  | none => exact (List.find?_eq_none.mp h _ (R.order.all j) ((edges _ _).mpr m)).elim
  | some i =>
    change i = j
    apply R.distinct
    have truth := List.find?_some h
    have g := (edges (R.wire i).1 e).mp truth
    have a := (R.wire i).1.edge
    have b := (R.wire j).1.edge
    have hi := (R.child i).1
    have hj := (R.child j).1
    rw [hi] at a g
    rw [hj] at b m
    have eq := Tree.unique_child a b g m
    have ends : ∀ p q : Direction D.tree, p.src = q.src → p.dst = q.dst → p = q := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl
      rfl
    exact ends _ _ eq (hi.trans hj.symm)

variable [DecidableEq J]

inductive Offer (R : RStep D d J) (X : Rotations B D L) (ns : List N)
    (all : ∀ n, n ∈ ns) (t : PairType) (S : Type) (j : J) where
  | chain (a : ChainData S E) (u : a.u = (L (R.wire j)).1) (v : a.v = (L (R.wire j)).2)
      (role : a.role = R.role t j)
      (used : ∃ G, SameCut a.path.graph G ∧ X.regions ns all (R.wire j) G a.path.left a.path.right)
  | lens (a : LensData.Raw S E) (u : a.u = (L (R.wire j)).1) (v : a.v = (L (R.wire j)).2)
      (role : a.role = R.role t j)
      (used : Lens.NonChain a.graph ∧ ∃ l r, X.regions ns all (R.wire j) a.graph l r)
      (orders : External.PertinentOrders a.graph X ns all (R.wire j))

structure Batch (R : RStep D d J) (X : Rotations B D L) (ns : List N)
    (all : ∀ n, n ∈ ns) (t : PairType) (S : Type) where
  offer : ∀ j, R.Offer X ns all t S j
  before : J × Bank → S
  owner : E → J
  owns : ∀ j e, D.expansion (R.wire j).1.src (R.wire j).1.dst e → owner e = j
  u : ∀ j, PortRecord (L (R.wire j)).1
  v : ∀ j, PortRecord (L (R.wire j)).2

end RStep

namespace Cuts
open Rotations
variable [DecidableEq E] [DecidableEq J] {G : Plane (Direction D.tree)} {x : TokenAt D}
  {r : G.Removal x} (c : Cuts D H) {Y : Rotations B D c.ports}
  (z : RStar D r) (g : Labelled D G) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
  {marks : Direction D.tree → E → Bool}
  (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
  (R : RStep D x.1 J)
  (ih : ∀ j, Situated H c.ports (Y.regions ns all) (Y.frames ns all) (R.wire j))
  (orders : ∀ j, flagAt H c.ports marks (R.wire j) = true →
    External.PertinentOrders (specimen (ih j)) Y ns all (R.wire j))

noncomputable def prepare (t : PairType) (before : J × Bank → S)
    (slots : J → ChainCells S) (id : J → Fin 10 → S) :
    R.Batch Y ns all t S where
  offer j := by
    cases h : flagAt H c.ports marks (R.wire j) with
    | false =>
      let spec := c.chain_data degree edges (ih j) h (slots j) (R.role t j)
      exact .chain spec.choose spec.choose_spec.1 spec.choose_spec.2.1
        spec.choose_spec.2.2.2.1 spec.choose_spec.2.2.2.2
    | true =>
      let a := reference (ih j) (R.child j) (R.role t j)
      exact .lens (c.rawLens z g degree a (id j)) rfl rfl rfl
        (reference_model (ih j) c.input edges (R.child j) (R.role t j) h) (orders j h)
  before := before
  owner := R.owner marks
  owns := R.owns_marked edges
  u j := PoleSpec.initialPort _ (c.port_bound degree _ _)
  v j := PoleSpec.initialPort _ (c.port_bound degree _ _)

end Cuts
end ConvexOrthogonal.SPQR
