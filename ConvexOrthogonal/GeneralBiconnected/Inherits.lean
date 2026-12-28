import ConvexOrthogonal.GeneralBiconnected.OracleRestriction
import ConvexOrthogonal.GeneralBiconnected.MixedLocal

/-! §4 le:22. Incidence-level restriction to an expansion.
A closed inner walk may start at any dart. The tag is read at the
actual occurrence of the open child side. -/
namespace ConvexOrthogonal.SPQR
variable {E : Type}

def Segment (p : Item E) (x : Side E) (t : PathType) : Prop :=
  (t = p.2.kind.left ∧ List.IsInfix x.darts p.2.left.darts) ∨
  (t = p.2.kind.right ∧ List.IsInfix x.darts p.2.right.darts) ∨
  (t = .I ∧ ∃ f ∈ p.1.inner, ∃ l, f.IsRotated l ∧ List.IsInfix x.darts l)

structure Inherits (p x : Item E) : Prop where
  shape : x.2.shape = p.2.shape
  edges : x.1.edges ⊆ p.1.edges
  inner : ∀ f ∈ x.1.inner, ∃ l ∈ p.1.inner, l.IsRotated f
  left : Segment p x.2.left x.2.kind.left
  right : Segment p x.2.right x.2.kind.right

theorem segment_of_occurs {p : Item E} {x : Side E} {t : PathType} (h : Oracle.Occurs p x t) :
    Segment p x t := by
  rcases h with a | b | ⟨e,f,hf,sub⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨e,f,hf,f,.refl _,sub⟩)

theorem inner_of_subset {G H : Plane E} (s : G.inner ⊆ H.inner) :
    ∀ f ∈ G.inner, ∃ l ∈ H.inner, l.IsRotated f :=
  fun f h => ⟨f,s h,.refl _⟩

end ConvexOrthogonal.SPQR
