import ConvexOrthogonal.GeneralBiconnected.RigidFrames

/-! §5.6. Union of the admissible rigid rotations. In the intended
application the list consists of the two mirror systems, possibly
coinciding. No assertion about their exhaustiveness is needed to
prove these local invariants. -/
namespace ConvexOrthogonal.SPQR
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {A : Wire D → Frame E → Prop} {H : Plane E}
  {u v : PoleSpec (Dart E)}

structure RFamily (D : Data N E V) (d : Direction D.tree) (J : Type) where
  orders : List (RStep D d J)
  nonempty : orders ≠ []

namespace RFamily

variable (R : RFamily D d J)

def region (F : Wire D → Region E) : Region E := fun G l r =>
  ∃ x ∈ R.orders, x.region F G l r

def frames (A : Wire D → Frame E → Prop) (f : Frame E) :=
  ∃ x ∈ R.orders, x.frames A f

def Wired (H : Plane E) (L : Ports D) (u v : PoleSpec (Dart E)) :=
  ∀ x ∈ R.orders, x.Wired H L u v

variable {R}

theorem Wired.surface (wired : R.Wired H L u v)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    Surface H D d u v (R.region F) (R.frames A) := by
  have one (x) (hx : x ∈ R.orders) :=
    (wired x hx).surface (fun j => ih _ (x.child j))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ R.nonempty
  have side := (one a ha).side
  obtain ⟨es,own,_⟩ := side.edges
  refine ⟨⟨side.separate,es,own,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro G l r ⟨x,hx,mem⟩
    obtain ⟨ys,hy,t⟩ := (one x hx).side.edges
    have eq := (List.perm_ext_iff_of_nodup hy.1 own.1).mpr
      (fun e => (hy.2 e).trans (own.2 e).symm)
    exact ⟨(t _ _ _ mem).1.trans eq,(t _ _ _ mem).2⟩
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).regular _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).connected _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).interior _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).marked _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).lengths _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).parts _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).outer _ _ _ mem
  · rintro G l r ⟨x,hx,mem⟩; exact (one x hx).euler _ _ _ mem
  · rintro f ⟨x,hx,ok⟩
    obtain ⟨fit,G,l,r,mem,real⟩ := (one x hx).builds f ok
    exact ⟨fit,G,l,r,⟨x,hx,mem⟩,real⟩

end RFamily
end ConvexOrthogonal.SPQR
