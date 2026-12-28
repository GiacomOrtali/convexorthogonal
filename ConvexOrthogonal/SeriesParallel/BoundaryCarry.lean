import ConvexOrthogonal.SeriesParallel.Region
import ConvexOrthogonal.SeriesParallel.BoundaryProper

/-! §4.1 le:boundary-faces. Transport complete inner walks and
both marked paths through all series and parallel orders. The
ambient plane is fixed throughout the descent. -/
namespace ConvexOrthogonal
namespace Plane
variable {E : Type} {G H : Plane E} {l r : Side E} {a b : List (Dart E)}

def ContainsPath (G : Plane E) (a : List (Dart E)) : Prop :=
  ∃ l ∈ G.outer :: G.inner, CyclicFactor a l

theorem ContainsPath.infix (h : G.ContainsPath b) (s : List.IsInfix a b) :
    G.ContainsPath a := by
  obtain ⟨l,m,x,y,e,hi⟩ := h
  exact ⟨l,m,x,y,e,s.trans hi⟩

def ContainsWalk (G : Plane E) (a : List (Dart E)) : Prop :=
  ∃ l ∈ G.outer :: G.inner, a.IsRotated l

theorem ContainsWalk.path (h : G.ContainsWalk a) : G.ContainsPath a := by
  obtain ⟨l,m,e⟩ := h
  obtain ⟨x,y,ea,el⟩ := Outer.split_rotation e
  exact ⟨l,m,y,x,el,ea.symm ▸ List.infix_refl _⟩

structure Carried (G H : Plane E) (l r : Side E) : Prop where
  left : G.ContainsPath l.darts
  right : G.ContainsPath r.darts
  inner : ∀ a ∈ H.inner, G.ContainsWalk a

def Carries (G : Plane E) (P : Region E) : Prop :=
  ∃ H l r, P H l r ∧ G.Carried H l r

namespace Carries
variable {P Q R : Region E} {u v a b c d e f : PoleSpec (Dart E)}

theorem series (h : G.Carries (Region.series P Q a b)) :
    G.Carries P ∧ G.Carries Q := by
  obtain ⟨_,_,_,⟨X,Y,z,m,n,_,rfl,_,rfl,rfl⟩,hl,hr,i⟩ := h
  rw [Side.linked_darts] at hl hr
  exact ⟨⟨X,_,_,m,hl.infix List.infix_append_right,hr.infix List.infix_append_left,
    fun _ e => i _ (List.mem_append_left _ e)⟩,Y,_,_,n,
    hl.infix List.infix_append_left,hr.infix List.infix_append_right,
    fun _ e => i _ (List.mem_append_right _ e)⟩

theorem parallel (h : G.Carries (Region.parallel P Q a b c d u v)) :
    G.Carries P ∧ G.Carries Q := by
  obtain ⟨_,_,_,⟨X,Y,z,m,n,_,rfl,_,rfl,rfl⟩,hl,hr,i⟩ := h
  have mid : G.ContainsPath (z.A.right.darts ++ z.B.left.darts) := (i _ List.mem_cons_self).path
  exact ⟨⟨X,_,_,m,hl,mid.infix List.infix_append_left,
    fun _ e => i _ (List.mem_cons_of_mem _ (List.mem_append_left _ e))⟩,Y,_,_,n,
    mid.infix List.infix_append_right,hr,
    fun _ e => i _ (List.mem_cons_of_mem _ (List.mem_append_right _ e))⟩

theorem triple (h : G.Carries (Region.triple P Q R a b c d e f u v)) :
    G.Carries P ∧ G.Carries Q ∧ G.Carries R := by
  obtain ⟨_,_,_,⟨X,Y,Z,k,m,n,o,_,rfl,_,rfl,rfl⟩,hl,hr,i⟩ := h
  have one : G.ContainsPath (k.X.right.darts ++ k.Y.left.darts) :=
    (i _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))).path
  have two : G.ContainsPath (k.Y.right.darts ++ k.Z.left.darts) := (i _ List.mem_cons_self).path
  refine ⟨⟨X,_,_,m,hl,one.infix List.infix_append_left,?_⟩,
    ⟨Y,_,_,n,one.infix List.infix_append_right,two.infix List.infix_append_left,?_⟩,
    Z,_,_,o,two.infix List.infix_append_right,hr,?_⟩
  · exact fun _ e => i _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_left _ e))))
  · exact fun _ e => i _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_right _ e))))
  · exact fun _ e => i _ (List.mem_cons_of_mem _ (List.mem_append_right _ e))

theorem either (h : G.Carries (Region.either P Q)) : G.Carries P ∨ G.Carries Q := by
  obtain ⟨x,l,r,m,c⟩ := h
  rcases m with i|i
  · exact .inl ⟨_,_,_,i,c⟩
  exact .inr ⟨_,_,_,i,c⟩

theorem both (h : G.Carries (Region.both P Q a b c d u v)) :
    G.Carries P ∧ G.Carries Q :=
  h.either.elim parallel (fun g => g.parallel.symm)

theorem six (h : G.Carries (Region.six P Q R a b c d e f u v)) :
    G.Carries P ∧ G.Carries Q ∧ G.Carries R := by
  rcases h.either with h|h
  · exact h.triple
  rcases h.either with h|h
  · obtain ⟨x,z,y⟩ := h.triple
    exact ⟨x,y,z⟩
  rcases h.either with h|h
  · obtain ⟨y,x,z⟩ := h.triple
    exact ⟨x,y,z⟩
  rcases h.either with h|h
  · obtain ⟨y,z,x⟩ := h.triple
    exact ⟨x,y,z⟩
  rcases h.either with h|h
  · obtain ⟨z,x,y⟩ := h.triple
    exact ⟨x,y,z⟩
  · obtain ⟨z,y,x⟩ := h.triple
    exact ⟨x,y,z⟩

end Carries
end Plane
end ConvexOrthogonal
