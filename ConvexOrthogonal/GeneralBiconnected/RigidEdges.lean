import ConvexOrthogonal.GeneralBiconnected.RigidScheme

/-! §5.6. For an R-node of arbitrary degree the tree cut partitions
the real edge labels. It supplies both the owner map used in the
expansion and the common label set for every choice of child planes. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {A : Wire D → Frame E → Prop} {H : Plane E}
  {u v : PoleSpec (Dart E)} {R : RStep D d J} {X : Parts J E}

theorem distinct_owner {es : J → List E} (own : ∀ j, Owns D (R.wire j).1 (es j))
    {i j : J} {e : E} (a : e ∈ es i) (b : e ∈ es j) : i = j := by
  apply R.distinct
  exact Classical.byContradiction fun ne => (own i).disjoint (own j) (R.child i) (R.child j)
    ne _ a _ b rfl

theorem assign {es : J → List E} (own : ∀ j, Owns D (R.wire j).1 (es j)) :
    ∃ owner : E → J, ∀ j, ∀ e ∈ es j, owner e = j := by
  classical
  let owner (e : E) := if h : ∃ j, e ∈ es j then h.choose else R.order.paths.l.1
  refine ⟨owner,?_⟩
  intro j e he
  have yes : ∃ k, e ∈ es k := ⟨j,he⟩
  unfold owner
  rw [dite_eq_left yes]
  exact distinct_owner own yes.choose_spec he

theorem owns {es : J → List E} (own : ∀ j, Owns D (R.wire j).1 (es j)) :
    Owns D d (R.order.keys.flatMap es) := by
  constructor
  · have all (xs : List J) (nd : xs.Nodup) : (xs.flatMap es).Nodup := by
      induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨h,n⟩ := List.nodup_cons.mp nd
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨(own x).1,ih n,?_⟩
        rintro e he _ hb rfl
        obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hb
        obtain rfl := distinct_owner own he h
        contradiction
    exact all _ R.order.nodup
  · intro e
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨j,_,mem⟩
      exact (R.child j).subset ((own j).2 _ |>.mp mem)
    · intro he
      obtain ⟨c,hc,ne,h⟩ := (D.children d.edge (by rw [R.rigid]; decide) _).mp he
      let x : Direction D.tree := ⟨c,d.src,hc⟩
      have ex : D.expansion x.src x.dst e := h
      obtain ⟨j,eq⟩ := R.all x ⟨rfl,ne⟩
      exact ⟨j,R.order.all _,(own j).2 _ |>.mpr (by rw [eq]; exact ex)⟩

theorem Belongs.follows (mem : R.Belongs X F)
    (ih : ∀ j, DataFor L F (R.wire j)) : (R.expand X).graph.FollowsRotation := by
  apply (R.expand X).follows R.planar.order
  intro j
  obtain ⟨_,_,track⟩ := (ih j).edges
  exact (track _ _ _ (mem j)).2

theorem Belongs.labelled (mem : R.Belongs X F)
    (ih : ∀ j, DataFor L F (R.wire j)) :
    ∀ j, Owns D (R.wire j).1 (X.item j).1.edges := by
  intro j
  obtain ⟨_,own,track⟩ := (ih j).edges
  have perm := (track _ _ _ (mem j)).1
  exact ⟨perm.symm.nodup own.1,fun e => perm.mem_iff.trans (own.2 e)⟩

theorem Belongs.edges (mem : R.Belongs X F)
    (ih : ∀ j, DataFor L F (R.wire j)) : Owns D d (R.expand X).graph.edges :=
  owns (es:=fun j => (X.item j).1.edges) (mem.labelled ih)

theorem Wired.side (wired : R.Wired H L u v) (ih : ∀ j, DataFor L F (R.wire j)) :
    SideData D d u v (R.region F) := by
  obtain ⟨es,h⟩ := Classical.axiomOfChoice fun j => (ih j).edges
  have he := owns (fun j => (h j).1)
  refine ⟨wired.separate,_,he,?_⟩
  rintro G l r ⟨Y,mem,rfl,rfl,rfl⟩
  have actual := mem.edges ih
  exact ⟨(List.perm_ext_iff_of_nodup actual.1 he.1).mpr
    (fun e => (actual.2 e).trans (he.2 e).symm),mem.follows ih⟩

theorem Belongs.regular (mem : R.Belongs X F)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    (R.expand X).graph.RegularBoundary (R.left X) (R.right X) :=
  (R.expand X).regular R.planar.simple (fun j => (ih j).regular _ _ _ (mem j))

theorem Belongs.connected (mem : R.Belongs X F)
    (ih : ∀ j, Situated H L F A (R.wire j)) : (R.expand X).graph.DartConnected :=
  (R.expand X).connected (fun j _ => (ih j).connected _ _ _ (mem j))
    (fun i _ j _ => R.planar.connected i j)

theorem Belongs.lengths (mem : R.Belongs X F)
    (ih : ∀ j, Situated H L F A (R.wire j)) :
    ∀ f ∈ (R.expand X).graph.inner, 2 ≤ f.length := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
    have le (ys : List (J × Bank)) : ys.length ≤ ((R.patch X).walk ys).length := by
      unfold Patch.walk
      induction ys with
      | nil => exact Nat.zero_le _
      | cons y ys ih =>
        rw [List.length_cons,List.flatMap_cons,List.length_append,Side.darts,List.length_cons]
        omega
    exact Nat.le_trans (R.planar.lengths _ hx) (le xs)
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    exact (ih j).lengths _ _ _ (mem j) _ hj

end ConvexOrthogonal.SPQR.RStep
