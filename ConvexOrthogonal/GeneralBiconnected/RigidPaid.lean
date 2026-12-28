import ConvexOrthogonal.GeneralBiconnected.RigidRoster

/-! §5.3. The list of paid turns is obtained by dropping initial
positions of each chain. Forgetting the right dart gives a sublist
of the artificial vertex slots, hence a witness of uniqueness. -/
namespace ConvexOrthogonal.Oracle
variable {J S K E : Type} {A : Layout S K E} {B : Bundle J S K E} {W : Wiring B A}
  {F : W.Front} {u v : PoleSpec (Dart E)} {q : State u v}

private theorem firsts (xs : List (S × S)) :
    (xs.map Prod.fst).Sublist (xs.map (fun p => [p.1,p.2])).flatten := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons p xs ih =>
    rw [List.map_cons,List.map_cons,List.flatten_cons]
    exact (ih.cons _).cons_cons _

private theorem projected (m : Component S K E) :
    (m.paid.map Prod.fst).Sublist m.auxiliary.flatten := by
  cases m with
  | frozen | lens => exact List.nil_sublist _
  | chain a => exact ((List.drop_sublist _ _).map _).trans (firsts a.cells.pairs)

theorem Bundle.paid_sublist (B : Bundle J S K E) :
    ((B.keys.flatMap (fun j => (B.model j).paid)).map Prod.fst).Sublist
      (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten := by
  induction B.keys with
  | nil => exact List.Sublist.slnil
  | cons j js ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.flatten_append]
    exact (projected _).append ih

namespace Wiring.Front.Full
variable [DecidableEq S] (p : F.Full q)
include p

theorem paid (nd : A.vertices.flatten.Nodup) :
    (B.keys.flatMap (fun j => (B.model j).paid)).Nodup := by
  obtain ⟨_,_,_,perm,_⟩ := p
  have n := perm.flatten.nodup nd
  rw [List.flatten_append] at n
  exact List.Nodup.of_map Prod.fst (((List.nodup_append.mp n).2.1).sublist B.paid_sublist)

theorem charged {z : S × S} (m : z ∈ B.keys.flatMap (fun j => (B.model j).paid)) :
    [z.1,z.2] ∈ A.vertices := by
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp m
  generalize e : B.model j = y at h
  cases y with
  | frozen | lens => exact (List.not_mem_nil h).elim
  | chain => exact (p.plan.auxiliary.chain hj e) _ (List.mem_of_mem_drop h)

end Wiring.Front.Full
end ConvexOrthogonal.Oracle
