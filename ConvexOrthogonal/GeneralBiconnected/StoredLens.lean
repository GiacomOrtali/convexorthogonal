import ConvexOrthogonal.GeneralBiconnected.DominanceRecover
import ConvexOrthogonal.GeneralBiconnected.RigidFixed

/-! §§5.2,5.6 le:lens-gadgets. Execute a recursive lookup at the
actual output pair of a lens. The retrieved state cannot be strictly
better. Set its external slots to the ones selected by the parent. -/
namespace ConvexOrthogonal.Lens.Embedding
open Recover Table PartialShape
variable {E : Type} {P : Region E} {B : Plane E} {k : PairType} {l r : Word}
    {u v u' v' : PoleSpec (Dart E)} {n : Nat} {C : State u v → Cost}

structure Restored (P : Region E) (B : Plane E) (k : PairType)
    (u v : PoleSpec (Dart E)) (l r : Word)
    (a : PortRecord u') (b : PortRecord v') (n : Nat) where
  item : Item E
  state : State u v
  member : P.items item
  valid : Witness B item.2 state k
  cost : Item.cost item = n
  read : Transfer item.2 state l r a b

variable [DecidableEq E]

def retrieve (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
    (iu : Interface u u') (iv : Interface v v') (a : PortRecord u') (b : PortRecord v')
    (read : Reads u'.inside.length v'.inside.length l r)
    (rep : ∀ i, P.items i → family B i)
    (incoming : ∀ q : State u v, q.ThreeCapState →
      C q = State.dominanceTable (Item.table (family B)) q)
    (back : Dominance.Read P C) (fee : offset B u v = some n) :
    Restored P B k u v l r a b n := by
  have in0 : Reads u.inside.length v.inside.length l r := by
    rwa [iu.degree,iv.degree]
  have found := (scan_offset hu hv incoming k in0.produces).trans fee
  let f := fun q : State u v =>
    if q.kind = k ∧ (q.L,q.R) = (summary l,summary r) then C q else none
  let pick := argmin (Enumeration.all u v) f found
  let q := pick.val
  have spec : q.kind = k ∧ (q.L,q.R) = (summary l,summary r) ∧ C q = some n := by
    have e : f q = some n := pick.property.2
    unfold f at e
    split at e
    · rename_i h; exact ⟨h.1,h.2,e⟩
    contradiction
  let ans := back q (in0.three spec.2.1) n spec.2.2
  let p := ans.built.p
  have hyp : Produces u.inside.length v.inside.length (q.L,q.R) := by
    rw [spec.2.1]; exact in0.produces
  have wit : Witness B p q k := by
    rw [← spec.1]
    exact (exact_state hu hv hyp (rep _ ans.built.member) ans.built.state ans.dom).2
  have mu := iu.matches hu wit.state.2.2.2.1 a
  have mv := iv.matches hv wit.state.2.2.2.2 b
  let t : State u v := {
    portU := iu.complete q.portU a
    portV := iv.complete q.portV b
    kind := p.kind
    L := summary p.L
    R := summary p.R
    realL := ⟨_,p.left_ok,rfl⟩
    realR := ⟨_,p.right_ok,rfl⟩
    balance := by rw [mu.spec.2.2,mv.spec.2.2]; exact p.balance }
  have m : p.HasState t := ⟨rfl,rfl,rfl,mu,mv⟩
  have label : (t.L,t.R) = (summary l,summary r) :=
    (congrArg₂ Prod.mk wit.state.2.1 wit.state.2.2.1).trans spec.2.1
  exact ⟨⟨_,p⟩,t,ans.built.member,
    ⟨wit.fixed,wit.follows,wit.conn,wit.nonchain,
      ⟨wit.regular.inner,wit.regular.left,wit.regular.right,
        wit.regular.left_end,wit.regular.right_end⟩,m,wit.kind,wit.free⟩,
    ans.built.cost,transfer m read label (iu.aligned _ _) (iv.aligned _ _)⟩

end ConvexOrthogonal.Lens.Embedding

namespace ConvexOrthogonal.SPQR.Surface
open Lens
variable {N E V : Type} {D : Data N E V} {H G : Plane E} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {P : Region E} {B : Frame E → Prop} {l r : Side E}

theorem lens_members (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (nc : NonChain G) (i : Item E) (mem : P.items i) :
    Embedding.family G i := by
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨s.fixed inp g mem,(tracks _ _ _ mem).2,s.connected _ _ _ mem,
    (s.nonChain inp g mem).mp nc,s.regular _ _ _ mem⟩

end ConvexOrthogonal.SPQR.Surface
