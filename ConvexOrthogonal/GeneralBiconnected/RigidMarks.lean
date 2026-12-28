import ConvexOrthogonal.GeneralBiconnected.RigidEdges

/-! §5.6. A pole block of the expanded skeleton is the concatenation
of the appropriate child blocks. The corresponding vertex at an
interior skeleton vertex is compared to the full input incidence list.
No angle assignments enter either verification. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {A : Wire D → Frame E → Prop} {H : Plane E}
  {u v : PoleSpec (Dart E)} {R : RStep D d J} {X : Parts J E}

theorem order_first (R : RStep D d J) (X : Parts J E) (x : J × Bank) (xs) :
    (x :: xs).flatMap (R.expand X).block =
      ((R.patch X).route x).start :: ((x :: xs).flatMap (R.expand X).block).tail := by
  rw [List.flatMap_cons,Patch.Skeleton.block,Series.Branch.darts,(R.expand X).first]
  rfl

theorem Belongs.blocks (mem : R.Belongs X F) (ih : ∀ j, Situated H L F A (R.wire j))
    (xs : List (J × Bank)) :
    (xs.flatMap (R.expand X).block).Perm (R.darts L xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs rec =>
    have step : ((R.expand X).block x).Perm (R.spec L x).inside := by
      obtain ⟨hu,hv⟩ := (ih x.1).marked _ _ _ (mem x.1)
      rcases x with ⟨j,_|_⟩
      · exact (X.item j).2.insideV hv
      · exact (X.item j).2.insideU hu
    exact step.append rec

theorem Belongs.marked (mem : R.Belongs X F) (wired : R.Wired H L u v)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    AtPole (R.expand X).graph (R.right X).start u ∧
    AtPole (R.expand X).graph (R.left X).start v := by
  have one (xs) (hx : xs ∈ R.order.rotations) :
      xs.flatMap (R.expand X).block ∈ (R.expand X).graph.vertices :=
    List.mem_append_left _ (List.mem_map_of_mem hx)
  constructor
  · have eq := R.order_first X R.order.paths.r R.order.U
    refine ⟨_,⟨?_,[],_,one _ List.mem_cons_self,List.append_nil _⟩,
      (mem.blocks ih _).trans wired.first⟩
    exact List.head?_eq_some_iff.mpr ⟨_,eq⟩
  · have eq := R.order_first X R.order.paths.l R.order.V
    refine ⟨_,⟨?_,[],_,one _ (List.mem_cons_of_mem _ List.mem_cons_self),List.append_nil _⟩,
      (mem.blocks ih _).trans wired.second⟩
    exact List.head?_eq_some_iff.mpr ⟨_,eq⟩

theorem Wired.interior (wired : R.Wired H L u v)
    (ih : ∀ j, Situated H L F A (R.wire j)) : Region.Interior H (R.region F) := by
  rintro G l r ⟨Y,mem,rfl,rfl,rfl⟩ w hw left right
  rcases List.mem_append.mp hw with hx | hx
  · obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
    change xs ∈ R.order.first :: R.order.second :: R.order.vertices at hxs
    rcases List.mem_cons.mp hxs with rfl | hx
    · exact (right (by rw [ROrder.first,R.order_first]; exact List.mem_cons_self)).elim
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (left (by rw [ROrder.second,R.order_first]; exact List.mem_cons_self)).elim
    obtain ⟨ys,hy,eq⟩ := wired.inside xs hx
    exact ⟨ys,hy,(mem.blocks ih _).trans eq⟩
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
    exact (ih j).interior.branch (Y.item j).2 (mem j) w hj

theorem Wired.fits (wired : R.Wired H L u v) (f : J → Frame E)
    (hf : ∀ j, (f j).Fits (L (R.wire j)).1 (L (R.wire j)).2) :
    (R.combine f).Fits u v := by
  have whole (xs : List (J × Bank)) : (xs.flatMap (block f)).Perm (R.darts L xs) := by
    induction xs with
    | nil => exact .refl _
    | cons x xs rec =>
      have one : (block f x).Perm (R.spec L x).inside := by
        rcases x with ⟨j,_|_⟩
        · exact (hf j).2
        · exact (hf j).1
      exact one.append rec
  exact ⟨(whole _).trans wired.first,(whole _).trans wired.second⟩

end ConvexOrthogonal.SPQR.RStep
