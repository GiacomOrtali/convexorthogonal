import ConvexOrthogonal.GeneralBiconnected.RigidLensOrders
import ConvexOrthogonal.GeneralBiconnected.RigidFixed
import ConvexOrthogonal.GeneralBiconnected.RotationSolution
import ConvexOrthogonal.GeneralBiconnected.RigidSpecimen

/-! §§2, 5.3. Compare the generated family with all regular
representations of the same pertinent graph. No non-chain test
or fixed choice of skeleton reflection is imposed here. -/
namespace ConvexOrthogonal
open SPQR
variable {N E V : Type} {K : N → Type} {D : Data N E V} {L : Ports D}
  {R : Rotations K D L} {ns : List N} {all : ∀ n, n ∈ ns} {i : Wire D}
  {H B : Plane E}

def Region.pertinent (B : Plane E) : Region E := fun G l r =>
  Lens.Embedding.Fixed B G ∧ G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary l r

namespace External
theorem PertinentOrders.regular (ext : PertinentOrders B R ns all i)
    (surface : Situated H L (R.regions ns all) (R.frames ns all) i) :
    Region.Includes (R.regions ns all i) (Region.pertinent B) (L i).1 (L i).2 := by
  intro G l r sys marked
  obtain ⟨t,rows,u,v⟩ := ext G l r sys.1 sys.2.1 sys.2.2.1 marked
  obtain ⟨_,P,a,b,mem,real⟩ := surface.builds _ (R.rotate_mem ns all t i)
  have change : SameRows G.vertices P.vertices :=
    ⟨rows.length.trans real.vertices.length_eq.symm,
      fun l m => by
        obtain ⟨x,hx,p⟩ := rows.toRight l m
        exact ⟨_,real.vertices.mem_iff.mpr hx,p⟩,
      fun l m => rows.toLeft _ (real.vertices.mem_iff.mp m)⟩
  have lu : l.start = a.start := Option.some.inj
    (v.symm.trans (congrArg List.head? real.startV))
  have rv : r.start = b.start := Option.some.inj
    (u.symm.trans (congrArg List.head? real.startU))
  obtain ⟨same,rfl,rfl⟩ := SameCut.of_rotations marked.parts real.part sys.2.1 real.rot
    marked.euler real.euler change marked.nonempty real.nonempty marked.cut real.cut lu rv
  exact ⟨P,same,mem⟩


theorem PertinentOrders.families (ext : PertinentOrders B R ns all i)
    (s : Situated H L (R.regions ns all) (R.frames ns all) i)
    (inp : H.Input) {l r : Side E} (g : R.regions ns all i B l r) :
    Region.EquivalentAt (R.regions ns all i) (Region.pertinent B) (L i).1 (L i).2 := by
  refine ⟨ext.regular s,?_⟩
  intro G a b k _
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨G,SameCut.refl (s.parts _ _ _ k),s.fixed inp g k,(tracks _ _ _ k).2,
    s.connected _ _ _ k,s.regular _ _ _ k⟩

theorem PertinentOrders.table
    (s : Situated H L (R.regions ns all) (R.frames ns all) i)
    (inp : H.Input) (ext : PertinentOrders (Rotations.specimen s) R ns all i) :
    (Item.table (R.regions ns all i).items : State (L i).1 (L i).2 → Table.Cost) =
      Item.table (Region.pertinent (Rotations.specimen s)).items := by
  obtain ⟨l,r,g⟩ := Classical.choose_spec (Rotations.specimen_exists s)
  exact (ext.families s inp g).table

end External
end ConvexOrthogonal
