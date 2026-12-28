import ConvexOrthogonal.GeneralBiconnected.RigidCandidates

/-! §5.3. Only a chain represented by a gadget needs the canonical
chain lists. A chain incident to a parent pole is always frozen, hence
its request must still be read in the original child family. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {X Y : Parts J E}
  {H : Plane E} {A : Wire D → Frame E → Prop} [DecidableEq J]

def Selected (R : RStep D d J) (Y : Parts J E) (F : Wire D → Region E) : Prop :=
  ∀ j, (if j ∈ R.atPole then F (R.wire j) else standard (F (R.wire j)))
    (Y.item j).1 (Y.item j).2.left (Y.item j).2.right

theorem select (mem : R.Belongs X F) (inp : H.Input)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    ∃ Z, Same X Z ∧ R.Selected Z F := by
  obtain ⟨Y,same,norm⟩ := standardize mem inp ih
  let Z : Parts J E := {
    item := fun j => if j ∈ R.atPole then X.item j else Y.item j
    owner := X.owner
    home := by
      intro j e m
      apply X.home j e
      split at m
      · exact m
      exact (same.cuts j).edges.mem_iff.mpr m }
  refine ⟨Z,⟨?_,?_,?_⟩,?_⟩
  · intro j
    simp only [Z]
    split
    · exact SameCut.refl (same.cuts j).source
    exact same.cuts j
  · intro j
    let l := fun t : Σ G : Plane E, Parallel.Branch G => t.2.left
    by_cases h : j ∈ R.atPole
    · exact congrArg l ((show Z.item j = X.item j from ite_eq_left h).symm)
    exact (same.left j).trans (congrArg l ((show Z.item j = Y.item j from ite_eq_right h).symm))
  · intro j
    let r := fun t : Σ G : Plane E, Parallel.Branch G => t.2.right
    by_cases h : j ∈ R.atPole
    · exact congrArg r ((show Z.item j = X.item j from ite_eq_left h).symm)
    exact (same.right j).trans (congrArg r ((show Z.item j = Y.item j from ite_eq_right h).symm))
  intro j
  let f := fun t : Σ G : Plane E, Parallel.Branch G =>
    (if j ∈ R.atPole then F (R.wire j) else standard (F (R.wire j))) t.1 t.2.left t.2.right
  change f (Z.item j)
  by_cases h : j ∈ R.atPole
  · rw [show Z.item j = X.item j from ite_eq_left h]
    unfold f
    rw [ite_eq_left h]
    exact mem j
  rw [show Z.item j = Y.item j from ite_eq_right h]
  unfold f
  rw [ite_eq_right h]
  exact norm j

theorem Flags.selected {flag : J → Bool} (flags : R.Flags F flag)
    (mem : R.Selected Y F) (t : PairType) :
    (R.candidates flag t).toFinset = R.eligible Y t := by
  apply Finset.ext
  intro j
  have nc : flag j = true ↔ Lens.NonChain (Y.item j).1 := by
    have m := mem j
    split at m
    · exact flags j _ _ _ m
    rcases m with ⟨g,_⟩ | ⟨_,_,_,_,_,cut,g⟩
    · exact flags j _ _ _ g
    exact (flags j _ _ _ g).trans (same_nonChain cut)
  have ex : R.order.exterior t = (R.exposure Y).outside t := by cases t <;> rfl
  rw [eligible_iff,candidates,List.mem_toFinset,List.mem_filter,
    and_iff_right (R.order.all j),Bool.and_eq_true,Bool.and_eq_true,
    nc,decide_eq_true_eq,decide_eq_true_eq,ex,List.mem_map,and_comm]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨k,b⟩,h,e⟩
    change k = j at e
    subst k
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(j,b),h,rfl⟩

end ConvexOrthogonal.SPQR.RStep
