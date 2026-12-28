import ConvexOrthogonal.GeneralBiconnected.InheritMeaning
import ConvexOrthogonal.GeneralBiconnected.GateRestriction
import ConvexOrthogonal.GeneralBiconnected.RAllOrders

/-! §4 le:22. Restrict any regular representation at an arbitrary
marked embedding, using only the external embedding order theorem.
The child is an embedding of the same pertinent graph for every
choice of parent and costs. -/
namespace ConvexOrthogonal.SPQR.Rotations
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports} {ns : List N}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))

noncomputable def underlying (ns : List N) (all : ∀ i, i ∈ ns) (r : Wire D) : Plane E :=
  specimen (situated c.input c.all_named inc ns all r)

theorem represents (r : Wire D) :
    Region.Includes (Region.pertinent (underlying inc ns all r)) (R.regions ns all r)
      (c.ports r).1 (c.ports r).2 := by
  let s := situated c.input c.all_named inc ns all r
  obtain ⟨_,_,g⟩ := Classical.choose_spec (specimen_exists s)
  intro G a b k _
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨G,SameCut.refl (s.parts _ _ _ k),s.fixed c.input g k,(tracks _ _ _ k).2,
    s.connected _ _ _ k,s.regular _ _ _ k⟩

theorem actual (r : Wire D) {x : Item E} (g : (R.regions ns all r).items x) :
    (Region.pertinent (underlying inc ns all r)).items x := by
  let s := situated c.input c.all_named inc ns all r
  obtain ⟨_,_,m⟩ := Classical.choose_spec (specimen_exists s)
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨s.fixed c.input m g,(tracks _ _ _ g).2,s.connected _ _ _ g,s.regular _ _ _ g⟩

theorem le_22 {r : Wire D} {j : Direction D.tree}
    (orders : External.PertinentOrders (underlying inc ns all r) R ns all r)
    {G : Plane E} (p : PartialShape G)
    (parent : Region.pertinent (underlying inc ns all r) G p.left p.right)
    {q : State (c.ports r).1 (c.ports r).2} (hs : p.HasState q) (child : r.1.Child j) :
    ∃ (w : Wire D) (x : Item E) (t : State (c.ports w).1 (c.ports w).2),
      w.1 = j ∧ (Region.pertinent (underlying inc ns all w)).items x ∧ x.2.HasState t ∧
      Inherits ⟨G,p⟩ x ∧ Subword ⟨G,p⟩ x.2.L x.2.kind.left ∧
      Subword ⟨G,p⟩ x.2.R x.2.kind.right ∧
      ∀ z ∈ Plane.darts x.1.edges, z ≠ x.2.left.start → z ≠ x.2.right.start →
        x.2.angle z = p.angle z := by
  have s := situated c.input c.all_named inc ns all r
  obtain ⟨A,same,mem⟩ := orders.regular s _ _ _ parent (Region.marking hs)
  have gen : (R.regions ns all r).items ⟨A,same.copy p⟩ := mem
  obtain ⟨w,e,x,t,g,st,h⟩ := inherits inc gen (same.state hs) child
  have rest := h.copy same
  exact ⟨w,x,t,e,actual inc w g,st,rest,rest.words.1,rest.words.2,rest.angles⟩

end ConvexOrthogonal.SPQR.Rotations
