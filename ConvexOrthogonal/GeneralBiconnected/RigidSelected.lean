import ConvexOrthogonal.GeneralBiconnected.RigidSelective

/-! §5.3. Geometric data of a selected tuple of branches. All marked
pole blocks have the given incidences. Non-chain children and every
child at a parent pole retain their own membership in the original
child family. -/
namespace ConvexOrthogonal.SPQR.RStep.Selected
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {Y : Parts J E}
  {H : Plane E} {A : Wire D → Frame E → Prop} [DecidableEq J]
  (sel : R.Selected Y F) (ih : ∀ j, Situated H L F A (R.wire j)) (j : J)

omit [DecidableEq J] in
private theorem chain_small (c : Chain.Path E) : ¬Lens.NonChain c.graph := by
  have f : Chain.OneFace c.graph c.left c.right :=
    ⟨c.lists.partition,c.lists.follows,rfl,rfl,c.lists.regular⟩
  rintro (ne | ⟨_,m,h⟩)
  · exact ne rfl
  have := f.degree m
  omega

include sel

theorem origin : ∃ K, SameCut (Y.item j).1 K ∧
    F (R.wire j) K (Y.item j).2.left (Y.item j).2.right := by
  have m := sel j
  have cut := SameCut.refl (Y.item j).2.U.partition
  split at m
  · exact ⟨_,cut,m⟩
  rcases m with ⟨g,_⟩ | ⟨_,_,_,_,K,e,g⟩
  · exact ⟨_,cut,g⟩
  exact ⟨K,e.symm,g⟩

theorem raw (h : j ∈ R.atPole ∨ Lens.NonChain (Y.item j).1) :
    F (R.wire j) (Y.item j).1 (Y.item j).2.left (Y.item j).2.right := by
  have m := sel j
  split at m
  · exact m
  rename_i outside
  have nc := h.resolve_left outside
  rcases m with ⟨g,_⟩ | ⟨c,e,_⟩
  · exact g
  exact (chain_small c (e ▸ nc)).elim

theorem canonical (away : j ∉ R.atPole) (chain : ¬ Lens.NonChain (Y.item j).1) :
    ∃ c : Chain.Path E, (Y.item j).1 = c.graph ∧
      (Y.item j).2.left = c.left ∧ (Y.item j).2.right = c.right := by
  have m := sel j
  rw [ite_eq_right away] at m
  rcases m with ⟨_,h⟩ | ⟨c,e,l,r,_⟩
  · exact (chain h).elim
  exact ⟨c,e,l,r⟩

include ih

theorem geometry :
    (Y.item j).1.RegularBoundary (Y.item j).2.left (Y.item j).2.right ∧
      (Y.item j).1.FollowsRotation ∧ (Y.item j).1.DartConnected := by
  obtain ⟨_,_,tracks⟩ := (ih j).side.edges
  by_cases raw : j ∈ R.atPole ∨ Lens.NonChain (Y.item j).1
  · have m := sel.raw j raw
    exact ⟨(ih j).regular _ _ _ m,(tracks _ _ _ m).2,(ih j).connected _ _ _ m⟩
  obtain ⟨c,e,l,r⟩ := sel.canonical j (fun m => raw (.inl m)) (fun h => raw (.inr h))
  rw [l,r,e]
  exact ⟨c.lists.regular,c.lists.follows,c.lists.connected⟩

theorem marked :
    AtPole (Y.item j).1 (Y.item j).2.right.start (L (R.wire j)).1 ∧
    AtPole (Y.item j).1 (Y.item j).2.left.start (L (R.wire j)).2 := by
  obtain ⟨_,e,g⟩ := sel.origin j
  obtain ⟨⟨a,ma,pa⟩,⟨b,mb,pb⟩⟩ := (ih j).marked _ _ _ g
  exact ⟨⟨a,e.symm.order ma,pa⟩,b,e.symm.order mb,pb⟩

theorem block (x : J × Bank) :
    ((R.expand Y).block x).Perm (R.spec L x).inside := by
  obtain ⟨a,b⟩ := sel.marked ih x.1
  rcases x with ⟨j,_|_⟩
  · exact (Y.item j).2.insideV b
  · exact (Y.item j).2.insideU a

theorem blocks (xs : List (J × Bank)) :
    (xs.flatMap (R.expand Y).block).Perm (R.darts L xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs rec => exact (sel.block ih x).append rec

theorem path {p : Chain.Path E} (inp : H.Input) (away : j ∉ R.atPole)
    {G : Plane E} (cut : SameCut p.graph G) (source : F (R.wire j) G p.left p.right) :
    (Y.item j).1 = p.graph ∧ (Y.item j).2.left = p.left ∧ (Y.item j).2.right = p.right := by
  obtain ⟨K,e,g⟩ := sel.origin j
  have noG : ¬ Lens.NonChain G := fun h => chain_small p ((same_nonChain cut).mpr h)
  obtain ⟨_,l,r⟩ := (ih j).chain_same inp source g noG
  have noK : ¬ Lens.NonChain K := fun h => noG (((ih j).nonChain inp source g).mpr h)
  obtain ⟨c,eq,left,_⟩ := sel.canonical j away (fun h => noK ((same_nonChain e).mp h))
  have same : c = p := by
    have := left.symm.trans l
    cases c; cases p; congr
  exact ⟨eq.trans (congrArg Chain.Path.graph same),l,r⟩

end ConvexOrthogonal.SPQR.RStep.Selected
