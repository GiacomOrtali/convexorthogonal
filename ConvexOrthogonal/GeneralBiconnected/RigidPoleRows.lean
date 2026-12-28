import ConvexOrthogonal.GeneralBiconnected.RigidPoleCells

/-! §5.3. Replace each compact pole angle by the actual sequence
of exterior slots of the reference. All neighboring junctions and
the frozen tail angles are kept. -/
namespace ConvexOrthogonal
namespace Oracle.Wiring
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {F : W.Front}

theorem Front.pole_tails (F : W.Front) (nd : B.keys.Nodup) :
    W.paths.l ≠ W.paths.r ∧
    (∀ x ∈ F.U, x ≠ W.paths.r ∧ x ≠ W.paths.l) ∧
    ∀ x ∈ F.V, x ≠ W.paths.r ∧ x ≠ W.paths.l := by
  have n := W.atVertices.symm.nodup (nodup_banks _ nd)
  rw [F.eq,List.flatten_cons,List.flatten_cons,List.nodup_append,List.nodup_append] at n
  have diff := n.2.2 W.paths.r List.mem_cons_self W.paths.l
    (List.mem_append_left _ List.mem_cons_self)
  refine ⟨diff.symm,?_,?_⟩
  · intro x m
    exact ⟨fun e => (List.nodup_cons.mp n.1).1 (e ▸ m),
      n.2.2 x (List.mem_cons_of_mem _ m) _ (List.mem_append_left _ List.mem_cons_self)⟩
  intro x m
  exact ⟨(n.2.2 _ List.mem_cons_self _ (List.mem_append_left _ (List.mem_cons_of_mem _ m))).symm,
    fun e => (List.nodup_cons.mp n.2.1.1).1 (e ▸ m)⟩

theorem frozen.exposed {xs : List (J × Bank)} (locked : frozen B xs) :
    xs.flatMap B.visible = xs.map B.before := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,e⟩ := locked x List.mem_cons_self
    rw [List.flatMap_cons,Bundle.visible,e,List.map_cons,
      ih (fun y m => locked y (List.mem_cons_of_mem _ m))]
    cases x.2 <;> rfl

end Oracle.Wiring

namespace SPQR.Mixed.Template.Prepared
open Oracle Wiring
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  {s : T.layout.Setting} {xs : List (J × Bank)} {x : J × Bank}
  {ds : List T.cells} [DecidableEq T.cells] [DecidableEq E] [DecidableEq J]

theorem matched_pole (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    (all : ∀ j, j ∈ T.bundle.keys) (locked : Wiring.frozen T.bundle (x :: xs))
    (ordinary : ∀ y ∈ xs, y ≠ T.wiring.paths.r ∧ y ≠ T.wiring.paths.l)
    {α : Nat}
    (entry : (T.wiring.update s (h.uniform s).prescription []).start q (h.signals s) x =
      .inr (α : Int))
    (m : ds ∈ T.layout.vertices) (cells : T.wiring.PoleCells (x :: xs) ds α) :
    Balances ((x :: xs).flatMap
      ((T.wiring.update s (h.uniform s).prescription []).block q (h.signals s)))
      (ds.map (name (h.signals s))) := by
  obtain ⟨tail,extra,sectors,split,om,src,len,eq,angle⟩ := cells
  rw [List.tail_cons] at split
  have locked' : Wiring.frozen T.bundle xs := fun _ e => locked _ (List.mem_cons_of_mem _ e)
  have live : xs.flatMap T.bundle.visible ⊆ T.layout.vertices.flatten := by
    rw [locked'.exposed]
    exact fun _ e => List.mem_flatten.mpr ⟨_,m,split.mem_iff.mpr
      (List.mem_append_left _ (List.mem_append_left _ e))⟩
  have rest := h.visible_signals fill all ordinary live
  rw [locked'.exposed] at rest
  obtain ⟨ta,ex⟩ := h.pole_tails fill m src om
    (len.trans (tailsFrom_length _ _ _ s _)) eq
  have out := split.map (name (h.signals s))
  rw [List.map_append,List.map_append,ta,ex] at out
  refine Balances.trans ?_ (balance_of_perm out.symm)
  refine Balances.trans (balance_of_perm ?_) (Balances.aggregate angle)
  obtain ⟨_,e⟩ := locked _ List.mem_cons_self
  have none : (T.bundle.model x.1).exposedCorners x.2 = [] := by
    rw [e]
    cases x.2 <;> rfl
  have yes : ∀ t ∈ (T.bundle.model x.1).exposedCorners x.2, h.signals s t = some 1 := by
    rw [none]; simp
  rw [List.flatMap_cons,Wiring.block,entry,List.cons_append,
    Component.inner_labels _ _ fill h.rows.all _ yes,none,List.map_nil,List.nil_append]
  apply List.Perm.cons
  rw [tailsFrom,List.flatMap_cons,List.map_append]
  refine (rest.append_left _).trans ?_
  simpa only [List.append_assoc,tailsFrom] using
    (List.perm_append_comm (l₁:=((T.bundle.model x.1).tailKeys T.layout s x.2).map
      (T.layout.stamp q s)) (l₂:=(xs.map T.bundle.before).map (name (h.signals s)))).append_right
      ((tailsFrom T.bundle T.layout s xs).map (T.layout.stamp q s))

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal
