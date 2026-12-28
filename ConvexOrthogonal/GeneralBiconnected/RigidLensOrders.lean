import ConvexOrthogonal.External.PertinentOrders
import ConvexOrthogonal.SeriesParallel.RemovalSame

/-! §5.3. The marked rotations of a pertinent graph determine the
inner faces and both open walks. This proves the direction of lens
coverage from the SPQR order hypothesis alone, once the children's
surface invariant has been established. -/
namespace ConvexOrthogonal.External
open SPQR
variable {N E V : Type} {K : N → Type} {D : Data N E V} {L : Ports D}
  {R : Rotations K D L} {ns : List N} {all : ∀ n, n ∈ ns} {i : Wire D}
  {H B : Plane E}

theorem PertinentOrders.includes (ext : PertinentOrders B R ns all i)
    (surface : Situated H L (fun j => (R.views ns all j).region)
      (fun j => (R.views ns all j).frames) i) :
    Region.Includes (R.views ns all i).region (Lens.Embedding.systems B) (L i).1 (L i).2 := by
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

end ConvexOrthogonal.External

