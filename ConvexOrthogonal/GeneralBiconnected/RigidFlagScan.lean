import ConvexOrthogonal.GeneralBiconnected.RigidFlag
import ConvexOrthogonal.GeneralBiconnected.RigidSupply

/-! §5.3. Compute a single branch flag for both skeleton mirrors.
The correctness proof uses one arbitrary tuple of rotations solely
to exhibit a specimen of the corresponding pertinent graph. -/
namespace ConvexOrthogonal.SPQR
open Mixed MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {B : N → Type}
  {X : Rotations B D L} {ns : List N} {all : ∀ n, n ∈ ns}
  {M : Scan J L d q} {H : Plane E} [DecidableEq E]

def flagAt (H : Plane E) (L : Ports D) (marks : Direction D.tree → E → Bool) (i : Wire D) :=
  branchFlag H (L i).1 (L i).2 (marks i.1)

def Templates.withMarks (Z : Templates J L d u v) (H : Plane E) (m : Mirrors D d J)
    (marks : Direction D.tree → E → Bool) : Templates J L d u v :=
  { Z with flags := fun _ j => flagAt H L marks (m.front.wire j) }

theorem Templates.marks_eq (Z : Templates J L d u v) (m : Mirrors D d J)
    (marks : Direction D.tree → E → Bool) (small : q.ThreeCapState) (b : Bool) (j : J) :
    ((Z.withMarks H m marks).scan m q small).flag b j =
      flagAt H L marks ((((Z.withMarks H m marks).scan m q small).order b).wire j) := by
  cases b
  · rfl
  · change flagAt _ _ _ (m.front.wire j) = flagAt _ _ _ (m.back.wire j)
    rw [m.labels]

namespace Mixed.Scan

theorem exampleOfFlags (input : H.Input) {marks : Direction D.tree → E → Bool}
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (flags : ∀ b j, M.flag b j = flagAt H L marks ((M.order b).wire j))
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L (X.regions ns all) (X.frames ns all) i)
    (b : Bool) (j : J) :
    ∃ G l r, X.regions ns all ((M.order b).wire j) G l r ∧ M.flag b j = nonChainFlag G := by
  have side := ih _ ((M.order b).child j)
  obtain ⟨_,G,l,r,g,_⟩ := side.builds _ (X.rotate_mem ns all (fun _ => ⟨false,.abc⟩) _)
  refine ⟨G,l,r,g,?_⟩
  rw [flags b j]
  exact Bool.eq_iff_iff.mpr ((side.flag_iff input g (edges _)).trans (nonChainFlag_iff G).symm)

variable [DecidableEq J]

/-- Obligations on the templates only. The classification of each
child is derived independently from the marked edge sets. -/
structure Materials (M : Scan J L d q) (X : Rotations B D L) (ns : List N)
    (all : ∀ n, n ∈ ns) : Prop where
  kits : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Supplied (M.order b) X ns all C
  templates : ∀ b, Compatible (M.order b) L q →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset, M.make b C ≠ none

theorem Materials.supplied (h : M.Materials X ns all) (input : H.Input)
    {marks : Direction D.tree → E → Bool}
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (flags : ∀ b j, M.flag b j = flagAt H L marks ((M.order b).wire j))
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L (X.regions ns all) (X.frames ns all) i) :
    M.Supplied X ns all :=
  ⟨exampleOfFlags input edges flags ih,h.kits,h.templates⟩

end Mixed.Scan
end ConvexOrthogonal.SPQR
