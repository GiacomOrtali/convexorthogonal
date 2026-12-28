import ConvexOrthogonal.GeneralBiconnected.TrimGate
import ConvexOrthogonal.GeneralBiconnected.InheritOrders

/-! §4 le:22. Compose actual restrictions. A segment of an inner
face is lifted through the cyclic shift of that face. A segment of
a linear boundary path only needs transitivity of infix. -/
namespace ConvexOrthogonal.SPQR
variable {E : Type} {p x y : Item E} {a b : Side E} {t : PathType}

theorem Segment.infix (h : Segment p b t) (m : List.IsInfix a.darts b.darts) :
    Segment p a t := by
  rcases h with ⟨e,s⟩ | ⟨e,s⟩ | ⟨e,f,hf,l,r,s⟩
  · exact .inl ⟨e,m.trans s⟩
  · exact .inr (.inl ⟨e,m.trans s⟩)
  · exact .inr (.inr ⟨e,f,hf,l,r,m.trans s⟩)

theorem Segment.lift (h : Segment x a t) (prev : Inherits p x) : Segment p a t := by
  rcases h with ⟨rfl,s⟩ | ⟨rfl,s⟩ | ⟨e,f,hf,l,r,s⟩
  · exact prev.left.infix s
  · exact prev.right.infix s
  obtain ⟨g,hg,v⟩ := prev.inner f hf
  exact .inr (.inr ⟨e,g,hg,l,v.trans r,s⟩)

theorem Inherits.refl (p : Item E) : Inherits p p :=
  ⟨rfl,fun _ h => h,fun f m => ⟨f,m,.refl _⟩,.inl ⟨rfl,List.infix_refl _⟩,
    .inr (.inl ⟨rfl,List.infix_refl _⟩)⟩

theorem Inherits.trans (u : Inherits p x) (v : Inherits x y) : Inherits p y := by
  refine ⟨v.shape.trans u.shape,List.Subset.trans v.edges u.edges,?_,v.left.lift u,v.right.lift u⟩
  intro f m
  obtain ⟨l,hl,r⟩ := v.inner _ m
  obtain ⟨g,hg,w⟩ := u.inner _ hl
  exact ⟨g,hg,w.trans r⟩

namespace Rotations
variable {N V : Type} {D : Data N E V} {K : N → Type} {L : Ports D}
    {R : Rotations K D L} {ns : List N} {all : ∀ i, i ∈ ns}
    {r : Wire D} {j : Direction D.tree}

theorem chain (mem : (R.regions ns all r).items p)
    (path : Relation.ReflTransGen Direction.Child r.1 j) :
    ∃ w : Wire D, w.1 = j ∧ Extracts p (R.regions ns all w) := by
  induction path with
  | refl => exact ⟨r,rfl,p,mem,.refl _⟩
  | tail _ child ih =>
    obtain ⟨v,rfl,x,m,h⟩ := ih
    obtain ⟨w,e,y,k,g⟩ := extract m child
    exact ⟨w,e,y,k,h.trans g⟩

end Rotations
end ConvexOrthogonal.SPQR
