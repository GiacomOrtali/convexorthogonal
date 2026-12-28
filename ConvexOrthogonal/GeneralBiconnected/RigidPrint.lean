import ConvexOrthogonal.GeneralBiconnected.RigidLocate

/-! §5.3. Insert the two reference poles into the list of vertices.
The removed entrances are the only original symbolic names that
are not needed. The exterior list at each pole is read from the
parent record, in its given order. -/
namespace ConvexOrthogonal.Oracle
open Position Bundle Wiring
variable {J K E : Type} {B : Bundle J (Position J) K E}
  {A : Layout (Position J) K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {F : W.Front} {q : State u v}
  (n : J × Bank → Nat)

def Bundle.printed (B : Bundle J (Position J) K E) (q : State u v)
    (first second : List (J × Bank)) (rest : List (List (J × Bank))) :=
  [B.endRow n q .right first,B.endRow n q .left second] ++
    rest.map (B.run n) ++ B.keys.flatMap (fun j => (B.model j).auxiliary)

namespace Wiring.Front

private theorem flatten (B : Bundle J (Position J) K E) (ls : List (List (J × Bank))) :
    B.run n ls.flatten = (ls.map (B.run n)).flatten := by
  induction ls with
  | nil => rfl
  | cons xs ls ih =>
    rw [List.flatten_cons,List.map_cons,List.flatten_cons,← ih,run,List.flatMap_append]
    rfl

theorem printed_unique (F : W.Front) (q : State u v) (sym : B.Symbolic)
    (nd : B.keys.Nodup) : (B.printed n q F.first F.second F.rest).flatten.Nodup := by
  have full := sym.unique n W nd q
  have perm :
      (B.before W.paths.r :: B.before W.paths.l ::
        (B.printed n q F.first F.second F.rest).flatten).Perm
      (B.run n W.vertices.flatten ++
       (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten ++
       (extra q .right ++ extra q .left)) := by
    classical
    have e : B.run n W.vertices.flatten =
        B.run n F.first ++ (B.run n F.second ++ (F.rest.map (B.run n)).flatten) := by
      rw [flatten,F.eq,List.map_cons,List.map_cons,List.flatten_cons,List.flatten_cons,← flatten]
      rfl
    rw [e]
    apply List.perm_iff_count.mpr
    intro p
    simp [printed,endRow,first,second,lead,List.count_cons]
    ac_rfl
  exact (List.nodup_cons.mp (List.nodup_cons.mp (perm.symm.nodup full)).2).2

theorem printed_degree (F : W.Front) (q : State u v)
    (sizes : ∀ l ∈ W.vertices, 2 ≤ l.length) :
    ∀ ds ∈ B.printed n q F.first F.second F.rest, 2 ≤ ds.length := by
  intro ds m
  rcases List.mem_append.mp m with real | artificial
  · rcases List.mem_append.mp real with pole | ordinary
    · rcases List.mem_cons.mp pole with rfl | m
      · exact end_size _ _ _ _ _
      obtain rfl := List.mem_singleton.mp m
      exact end_size _ _ _ _ _
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp ordinary
    exact (sizes xs (by rw [F.eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).trans
      (run_size n B xs)
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp artificial
  exact Component.minimum a

variable [DecidableEq J] (sym : B.Symbolic)
    (nd : B.keys.Nodup) (sizes : ∀ l ∈ W.vertices, 2 ≤ l.length)
    (shape : A.vertices = B.printed n q F.first F.second F.rest)
    (fix : A.prescription = source q)
    (depth : ∀ x : J × Bank, n x = ((B.model x.1).tailKeys A (initial A) x.2).length)

include sym nd sizes shape fix depth

theorem full_print : F.Full q := by
  have count := mark_count n (fun x => (B.model x.1).tailKeys A (initial A) x.2) depth
  have first : F.first ∈ W.vertices := by rw [F.eq]; exact List.mem_cons_self
  have second : F.second ∈ W.vertices := by rw [F.eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨B.run n,B.endRow n q .right F.first,B.endRow n q .left F.second,
    List.Perm.of_eq shape,?_,?_,?_⟩
  · intro xs m
    have valid : xs ∈ W.vertices := by rw [F.eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    have h : Wiring.omitted A (B.run n xs) = xs.flatMap (mark n) := by
      rw [Wiring.omitted,fix]; exact sym.omitted n _ _
    exact ⟨by rw [h]; exact B.split_run n xs,sym.run_locate n nd valid (sizes _ valid),
      by rw [h]; exact count _⟩
  · refine ⟨F.first.flatMap (mark n),extra q .right,q.portU.exterior,
      Bundle.Symbolic.end_split n q _ _ _ F.atU,?_,sym.end_locate n nd _ _ first (sizes _ first),
      count _,?_,q.portU.exterior_sum⟩
    · rw [Wiring.omitted,fix]; exact sym.end_omitted n _ _ _ _
    rw [fix]; exact extra_source q .right
  refine ⟨F.second.flatMap (mark n),extra q .left,q.portV.exterior,
    Bundle.Symbolic.end_split n q _ _ _ F.atV,?_,sym.end_locate n nd _ _ second (sizes _ second),
    count _,?_,q.portV.exterior_sum⟩
  · rw [Wiring.omitted,fix]; exact sym.end_omitted n _ _ _ _
  rw [fix]; exact extra_source q .left

end Wiring.Front
end ConvexOrthogonal.Oracle
