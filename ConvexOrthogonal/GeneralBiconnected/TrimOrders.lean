import ConvexOrthogonal.GeneralBiconnected.TrimReach

/-! §4 le:22. Regular partial representations in de:19 may fail
to extend. The only marks required here identify the two poles.
There are no port records, inequalities on exposed angles, states,
or restrictions on the number of caps beyond de:19 itself. -/
namespace ConvexOrthogonal.SPQR.Rotations
open PartialShape
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {K : N → Type} {c : Cuts D H} {R : Rotations K D c.ports} {ns : List N}
    {all : ∀ i, i ∈ ns} {W : N → Plane (Direction D.tree)}
    (inc : ∀ w, (R w).Incidences H (W w.1.src))

theorem le_22_regular {r : Wire D} {j : Direction D.tree}
    (orders : External.PertinentOrders (underlying inc ns all r) R ns all r)
    {G : Plane E} (p : PartialShape G)
    (parent : Region.pertinent (underlying inc ns all r) G p.left p.right)
    (u : AtPole G p.right.start (c.ports r).1) (v : AtPole G p.left.start (c.ports r).2)
    (path : Relation.ReflTransGen Direction.Child r.1 j) :
    ∃ (w : Wire D) (x : Item E),
      w.1 = j ∧ (Region.pertinent (underlying inc ns all w)).items x ∧
      AtPole x.1 x.2.right.start (c.ports w).1 ∧ AtPole x.1 x.2.left.start (c.ports w).2 ∧
      Inherits ⟨G,p⟩ x ∧ Subword ⟨G,p⟩ x.2.L x.2.kind.left ∧
      Subword ⟨G,p⟩ x.2.R x.2.kind.right ∧
      ∀ z ∈ Plane.darts x.1.edges, z ≠ x.2.left.start → z ≠ x.2.right.start →
        x.2.angle z = p.angle z := by
  have s := situated c.input c.all_named inc ns all r
  have mark : Region.Marking G p.left p.right (c.ports r).1 (c.ports r).2 := by
    refine ⟨p.partition,p.euler,p.cut,u,v,?_⟩
    intro f m e
    have rot := (p.internal f m).2.1
    rw [e] at rot
    change (0 : Int) = 4 at rot
    omega
  obtain ⟨A,same,mem⟩ := orders.regular s _ _ _ parent mark
  have gen : (R.regions ns all r).items ⟨A,same.copy p⟩ := mem
  obtain ⟨w,e,x,g,h⟩ := chain gen path
  have atW := (situated c.input c.all_named inc ns all w).marked _ _ _ g
  have rest := h.copy same
  exact ⟨w,x,e,actual inc w g,atW.1,atW.2,rest,rest.words.1,rest.words.2,rest.angles⟩

end ConvexOrthogonal.SPQR.Rotations
