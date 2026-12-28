import ConvexOrthogonal.SeriesParallel.CompactOutput

/-!
§4.5 th:28. The emitted data determine even the facial walks.
The distinguished dart fixes the start of the outside face.
Internal faces may still be listed in any order and started
at any cyclic position.
-/
namespace ConvexOrthogonal.Recover.Compact.Tape
open Plane Plane.Outer
variable {E : Type} {H G K : Plane E} {s z : Shape E}
    {d : Dart E} {l : Tape E}

theorem Represents.faces (g : Represents l d G s) (k : Represents l d K z)
    (hi : H.Input) (hg : Embeds H G) (hk : Embeds H K) :
    SameCut G K ∧ s = z := by
  classical
  obtain ⟨v,_,eq⟩ := g.unique k hi hg
  have rot : rotation G = rotation K := by unfold rotation; rw [v]
  have first := face_cycle hg.part hg.rot (w:=G.outer) List.mem_cons_self
  rw [rot] at first
  have memG : d ∈ G.outer := by
    obtain ⟨a,e⟩ := List.head?_eq_some_iff.mp g.start
    simp [e]
  have memK : d ∈ K.outer := by
    obtain ⟨a,e⟩ := List.head?_eq_some_iff.mp k.start
    simp [e]
  have cyc := first.intersect (face_cycle hk.part hk.rot (w:=K.outer) List.mem_cons_self)
    hg.part.outer_nodup hk.part.outer_nodup
    memG memK
  have outer := SameCut.same_start hg.part.outer_nodup cyc (g.start.trans k.start.symm)
  have size := hg.faceSize _ List.mem_cons_self
  obtain ⟨a,b,c,h⟩ : ∃ a b c, G.outer = a :: b :: c := by
    cases e : G.outer with
    | nil => simp [e] at size
    | cons a l =>
      cases l with
      | nil => simp [e] at size
      | cons b c => exact ⟨a,b,c,rfl⟩
  have gne : ∀ f ∈ G.inner, f ≠ [] := by
    intro f m
    have := hg.faceSize f (List.mem_cons_of_mem _ m)
    rintro rfl
    contradiction
  have kne : ∀ f ∈ K.inner, f ≠ [] := by
    intro f m
    have := hk.faceSize f (List.mem_cons_of_mem _ m)
    rintro rfl
    contradiction
  have cut := SameCut.of_rotations (r:=⟨a,[]⟩) (l:=⟨b,c⟩)
    (r':=⟨a,[]⟩) (l':=⟨b,c⟩) hg.part hk.part hg.rot hk.rot hg.euler hk.euler
    (by rw [v]; exact .refl _) gne kne h (outer.symm.trans h) rfl rfl
  exact ⟨cut.1,eq⟩

end ConvexOrthogonal.Recover.Compact.Tape
