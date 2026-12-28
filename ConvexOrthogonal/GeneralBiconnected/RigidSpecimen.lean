import ConvexOrthogonal.GeneralBiconnected.RigidInputFlag
import ConvexOrthogonal.GeneralBiconnected.RigidLensCells

/-! §§5.2–5.3. Produce the graph stored in an auxiliary lens query
from a single arbitrary rotation of the child. In the chain case
produce the unique oriented path with its marked endpoints. Neither
alternative uses an admissible shape or a finite table value. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle
variable {N E V J : Type} {D : Data N E V} {H : Plane E} {L : Ports D}
  {K : N → Type} {X : Rotations K D L} {ns : List N} {all : ∀ i, i ∈ ns}
  {i : Wire D} {d : Direction D.tree}

namespace Rotations

theorem specimen_exists (s : Situated H L (X.regions ns all) (X.frames ns all) i) :
    ∃ G l r, X.regions ns all i G l r := by
  obtain ⟨_,G,l,r,g,_⟩ := s.builds _ (X.rotate_mem ns all (fun _ => ⟨false,.abc⟩) i)
  exact ⟨G,l,r,g⟩

noncomputable def specimen (s : Situated H L (X.regions ns all) (X.frames ns all) i) :=
  Classical.choose (specimen_exists s)

noncomputable def reference (s : Situated H L (X.regions ns all) (X.frames ns all) i)
    (child : d.Child i.1) (k : PairType) : LensRef D d :=
  ⟨i,child,k,specimen s⟩

variable [DecidableEq E] (s : Situated H L (X.regions ns all) (X.frames ns all) i)
  (input : H.Input) {marks : Direction D.tree → E → Bool}
  (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)

include input edges

theorem reference_model (child : d.Child i.1) (k : PairType)
    (branch : flagAt H L marks i = true) :
    let a := reference s child k
    Lens.NonChain a.base ∧ ∃ l r, X.regions ns all a.wire a.base l r := by
  obtain ⟨l,r,g⟩ := Classical.choose_spec (specimen_exists s)
  exact ⟨(s.flag_iff input g (edges _)).mp branch,l,r,g⟩

include s in
theorem path_model (chain : flagAt H L marks i = false) :
    ∃ c : Chain.Path E, c.Ports (L i).1 (L i).2 ∧
      ∃ G, SameCut c.graph G ∧ X.regions ns all i G c.left c.right := by
  obtain ⟨G,l,r,g⟩ := specimen_exists s
  have nc : ¬Lens.NonChain G := fun h =>
    Bool.false_ne_true (chain.symm.trans ((s.flag_iff input g (edges _)).mpr h))
  obtain ⟨c,ports,stable⟩ := s.chain input g nc
  obtain ⟨same,rfl,rfl⟩ := stable _ _ _ g
  exact ⟨c,ports,G,same.symm,g⟩

end Rotations

namespace Cuts
open Rotations
variable [DecidableEq E] {G : Plane (Direction D.tree)} {x : TokenAt D}
  {r : G.Removal x} (c : Cuts D H) {R : Rotations K D c.ports}
  (z : RStar D r) (g : Labelled D G) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
  {marks : Direction D.tree → E → Bool}
  (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
  (s : Situated H c.ports (R.regions ns all) (R.frames ns all) i)

include z g edges in
theorem reference_valid (child : x.1.Child i.1) (k : PairType)
    (branch : flagAt H c.ports marks i = true)
    (orders : External.PertinentOrders (specimen s) R ns all i) :
    (reference s child k).Valid (R.regions ns all) c.ports := by
  obtain ⟨nc,l,t,m⟩ := reference_model s c.input edges child k branch
  exact ⟨⟨orders.includes s,s.lens_superset c.input m nc⟩,
    c.outside_at z g child.1 i.2,c.outside_at z g child.1 (!i.2)⟩

include degree edges s in
theorem chain_data (chain : flagAt H c.ports marks i = false)
    (slots : ChainCells J) (role : PairType) :
    ∃ a : ChainData J E, a.u = (c.ports i).1 ∧ a.v = (c.ports i).2 ∧
      a.cells = slots ∧ a.role = role ∧
      ∃ G, SameCut a.path.graph G ∧ R.regions ns all i G a.path.left a.path.right := by
  obtain ⟨p,h,rest⟩ := path_model s c.input edges chain
  exact ⟨⟨slots,p,_,_,h,PoleSpec.initialPort _ (c.port_bound degree _ _),
    PoleSpec.initialPort _ (c.port_bound degree _ _),role⟩,rfl,rfl,rfl,rfl,rest⟩

end Cuts
end ConvexOrthogonal.SPQR
