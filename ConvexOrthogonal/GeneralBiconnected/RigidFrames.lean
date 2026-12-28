import ConvexOrthogonal.GeneralBiconnected.RigidMarks

/-! §5.6. A rigid rotation system combines the frame of each child.
The plane expansion realizes that combined frame even when no
assignment of sectors on the expanded plane exists. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {A : Wire D → Frame E → Prop} {H : Plane E}
  {u v : PoleSpec (Dart E)} {R : RStep D d J} {X : Parts J E}

theorem Belongs.realized (mem : R.Belongs X F)
    (ih : ∀ j, Situated H L F A (R.wire j)) (f : J → Frame E)
    (U : ∀ j, (X.item j).2.U.darts = (f j).U)
    (V : ∀ j, (X.item j).2.V.darts = (f j).V)
    (others : ∀ j, (X.item j).2.others = (f j).rest) :
    (R.combine f).Realized (R.expand X).graph (R.left X) (R.right X) := by
  have blocks : block f = (R.expand X).block := by
    funext x
    rcases x with ⟨j,_|_⟩
    · exact (V j).symm
    · exact (U j).symm
  have extra : (fun j => (f j).rest) = (fun j => (R.expand X).branch j |>.others) :=
    funext fun j => (others j).symm
  refine ⟨(R.expand X).partitions,(R.expand X).euler_graph,
    mem.follows (fun j => (ih j).side),(R.expand X).cut,?_,?_,?_,?_⟩
  · rw [combine,blocks,extra]
    exact .refl _
  · rw [combine,blocks]; exact R.order_first X _ _
  · rw [combine,blocks]; exact R.order_first X _ _
  · intro l hl
    have := mem.lengths ih l hl
    rintro rfl
    contradiction

theorem Wired.builds (wired : R.Wired H L u v)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    Frame.Builds (R.frames A) (R.region F) u v := by
  rintro _ ⟨f,allowed,rfl⟩
  have child (j) := (ih j).builds (f j) (allowed j)
  refine ⟨wired.fits f (fun j => (child j).1),?_⟩
  have one (j) : ∃ z : Σ G : Plane E, Parallel.Branch G,
      F (R.wire j) z.1 z.2.left z.2.right ∧
      z.2.U.darts = (f j).U ∧ z.2.V.darts = (f j).V ∧ z.2.others = (f j).rest := by
    obtain ⟨G,l,r,mem,h⟩ := (child j).2
    exact ⟨⟨G,h.branch⟩,mem,h.dartsU,h.dartsV,rfl⟩
  obtain ⟨item,ok⟩ := Classical.axiomOfChoice one
  have own (j) : Owns D (R.wire j).1 (item j).1.edges := by
    obtain ⟨_,h,t⟩ := (ih j).side.edges
    have eq := (t _ _ _ (ok j).1).1
    exact ⟨eq.symm.nodup h.1,fun e => eq.mem_iff.trans (h.2 e)⟩
  obtain ⟨owner,home⟩ := assign (es:=fun j => (item j).1.edges) own
  let X : Parts J E := ⟨item,owner,home⟩
  have mem : R.Belongs X F := fun j => (ok j).1
  exact ⟨_,_,_,⟨X,mem,rfl,rfl,rfl⟩,mem.realized ih f (fun j => (ok j).2.1)
    (fun j => (ok j).2.2.1) (fun j => (ok j).2.2.2)⟩

/-- All surface invariants in one rigid order follow from the
skeleton incidence tests and the same invariants of the children. -/
theorem Wired.surface (wired : R.Wired H L u v)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    Surface H D d u v (R.region F) (R.frames A) := by
  refine ⟨wired.side (fun j => (ih j).side),?_,?_,wired.interior ih,?_,?_,?_,?_,?_,
    wired.builds ih⟩
  · rintro _ _ _ ⟨_,mem,rfl,rfl,rfl⟩
    exact mem.regular ih
  · rintro _ _ _ ⟨_,mem,rfl,rfl,rfl⟩
    exact mem.connected ih
  · rintro _ _ _ ⟨_,mem,rfl,rfl,rfl⟩
    exact mem.marked wired ih
  · rintro _ _ _ ⟨_,mem,rfl,rfl,rfl⟩
    exact mem.lengths ih
  · rintro _ _ _ ⟨X,_,rfl,_,_⟩
    exact (R.expand X).partitions
  · rintro _ _ _ ⟨X,_,rfl,rfl,rfl⟩
    exact (R.expand X).cut
  · rintro _ _ _ ⟨X,_,rfl,_,_⟩
    exact (R.expand X).euler_graph

end ConvexOrthogonal.SPQR.RStep
