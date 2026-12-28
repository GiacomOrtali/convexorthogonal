import ConvexOrthogonal.GeneralBiconnected.RRemovalFaces
import ConvexOrthogonal.PlaneGraphs.TrialData

/-!
# §5.4. Use the same face coordinates across outer-face choices

The full map is indexed once. Moving the outer-face marker leaves the
walk lists unchanged up to permutation, while switching the stored
edge orientations requires the same switch on the two reference darts.
-/
namespace ConvexOrthogonal.SPQR.RStep.CutFaces
open Oracle Plane
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
    {R : RStep D d J} {W G : Plane (Direction D.tree)}
    {l : List (Dart (Direction D.tree))} {p : Direction D.tree → Bool}

def reorder (f : R.CutFaces G) (eq : (G.outer :: G.inner).Perm (W.outer :: W.inner)) :
    R.CutFaces W where
  side := f.side
  left := f.left
  right := f.right
  hf := eq.mem_iff.mp f.hf
  hg := eq.mem_iff.mp f.hg
  atLeft := f.atLeft
  atRight := f.atRight
  separate := f.separate
  pathL := f.pathL
  pathR := f.pathR

private theorem restore {s} (hs : s ∈ (W.switch p).outer :: (W.switch p).inner) :
    s.map (Dart.switch p) ∈ W.outer :: W.inner := by
  change s ∈ (W.outer :: W.inner).map (List.map (Dart.switch p)) at hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  simpa [Function.comp_def] using ht

def unswitch (f : R.CutFaces (W.switch p)) : R.CutFaces W where
  side := f.side ^^ p d
  left := f.left.map (Dart.switch p)
  right := f.right.map (Dart.switch p)
  hf := restore f.hf
  hg := restore f.hg
  atLeft := List.mem_map_of_mem (f:=Dart.switch p) f.atLeft
  atRight := by
    have mem := List.mem_map_of_mem (f:=Dart.switch p) f.atRight
    have eq : (!f.side ^^ p d) = !(f.side ^^ p d) := by cases f.side <;> cases p d <;> rfl
    change (d,!f.side ^^ p d) ∈ _ at mem
    rwa [eq] at mem
  separate := by
    intro mem
    obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
    have same := congrArg (Dart.switch p) e
    rw [Dart.switch_twice] at same
    have orig : x = (d,f.side) := by simpa [Dart.switch] using same
    exact f.separate (orig ▸ hx)
  pathL x hx := by
    rw [List.map_map]
    exact f.pathL x hx
  pathR x hx := by
    rw [List.map_map]
    exact f.pathR x hx

variable [DecidableEq (Direction D.tree)]

def restoreFace (f : R.CutFaces (W.atFace l)) (hl : l ∈ W.outer :: W.inner) :
    R.CutFaces W :=
  f.reorder (List.perm_cons_erase hl).symm

def restoreTrial (f : R.CutFaces (W.trial l)) (hl : l ∈ W.outer :: W.inner) :
    R.CutFaces W :=
  restoreFace (unswitch f) hl

end ConvexOrthogonal.SPQR.RStep.CutFaces
