import ConvexOrthogonal.SeriesParallel.EnumeratedTables
import ConvexOrthogonal.SeriesParallel.SeriesEquivalence

/-! §4.2 co:series. Both children may vary their plane embedding.
The parent cost is defined via the incidence cuts and valid parent
assignments, independently of any child table or transition. -/
namespace ConvexOrthogonal.Series
open Table
variable {E : Type} [DecidableEq E] {u v w w' : PoleSpec (Dart E)}

def first (P : Plane E → Prop) (w : PoleSpec (Dart E)) (a : Item E) :=
  P a.1 ∧ a.2.right.start ∉ w.inside

def second (Q : Plane E → Prop) (w' : PoleSpec (Dart E)) (b : Item E) :=
  Q b.1 ∧ b.2.left.start ∉ w'.inside

noncomputable def parentCost (P Q : Plane E → Prop) (w w' : PoleSpec (Dart E))
    (s : State u v) :=
  minimum fun n => ∃ G H, P G ∧ Q H ∧ ParentAt G H w w' s n

theorem series_minimum {P Q : Plane E → Prop}
    (disj : ∀ G H, P G → Q H → (G.edges ++ H.edges).Nodup)
    (rg : ∀ G, P G → G.FollowsRotation) (rh : ∀ H, Q H → H.FollowsRotation)
    (s : State u v) :
    Enumeration.series (w := w) (w' := w')
        (Item.table (first P w)) (Item.table (second Q w')) s = parentCost P Q w w' s := by
  rw [Enumeration.series_exact,exactCost,parentCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨x,y,⟨⟨pg,du⟩,hx⟩,⟨⟨qh,dv⟩,hy⟩,ok⟩,eq⟩
    exact ⟨G,H,pg,qh,(le_24 s n w w' (disj G H pg qh) (rg G pg) (rh H qh)).mpr
      ⟨p,q,x,y,hx,hy,ok,du,dv,eq⟩⟩
  · rintro ⟨G,H,pg,qh,h⟩
    obtain ⟨p,q,x,y,hx,hy,ok,du,dv,eq⟩ :=
      (le_24 s n w w' (disj G H pg qh) (rg G pg) (rh H qh)).mp h
    exact ⟨(⟨G,p⟩,⟨H,q⟩),⟨x,y,⟨⟨pg,du⟩,hx⟩,⟨⟨qh,dv⟩,hy⟩,ok⟩,eq⟩

end ConvexOrthogonal.Series
