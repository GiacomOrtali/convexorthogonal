import ConvexOrthogonal.GeneralBiconnected.OracleBlockKeys

/-! §5.3, the common cyclic order test at a skeleton vertex.
Each frozen child supplies an ordered block. For an unfrozen child
only its incident dart set matters. Enumerate the permutations inside
each such block, respecting the prescribed order of the blocks. -/
namespace ConvexOrthogonal.Oracle
open Angles PartialShape
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting}

namespace Component

def choices (A : Layout D K E) (s : A.Setting) : Component D K E → Bank → List (List (Dart E))
  | .frozen k,.left => [(s k).2.block]
  | .frozen k,.right => [(s k).1.block]
  | .chain x,.left => [x.v.inside]
  | .chain x,.right => [x.u.inside]
  | .lens x,.left => x.v.inside.permutations
  | .lens x,.right => x.u.inside.permutations

def orderOf (A : Layout D K E) (s : A.Setting) : Component D K E → Bank → Option (List (Dart E))
  | .frozen k,.left => some (s k).2.order
  | .frozen k,.right => some (s k).1.order
  | _,_ => none

def locked : Component D K E → Bool
  | .frozen _ => true
  | _ => false

end Component

namespace Wiring

def orders (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting) :
    List (J × Bank) → List (List (Dart E))
  | [] => [[]]
  | x :: xs => ((B.model x.1).choices A s x.2).flatMap fun t =>
      (orders B A s xs).map fun rest => t ++ rest

def readings (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) :=
  xs.filterMap fun x => (B.model x.1).orderOf A s x.2

def accepts (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) : Prop :=
  ∃ ds ∈ orders B A s xs, ∀ row ∈ readings B A s xs, List.IsRotated row ds

def acceptsPole (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) {p : PoleSpec (Dart E)} (a : PortRecord p) : Prop :=
  (∀ x ∈ xs, (B.model x.1).locked = true) ∧ a.block ∈ orders B A s xs ∧
  ∀ row ∈ readings B A s xs, List.IsRotated row a.order

instance [DecidableEq E] (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) : Decidable (accepts B A s xs) := by
  unfold accepts
  infer_instance

instance [DecidableEq E] (B : Bundle J D K E) (A : Layout D K E) (s : A.Setting)
    (xs : List (J × Bank)) {p : PoleSpec (Dart E)} (a : PortRecord p) :
    Decidable (acceptsPole B A s xs a) := by
  unfold acceptsPole
  infer_instance

theorem locked_iff {xs : List (J × Bank)} :
    (∀ x ∈ xs, (B.model x.1).locked = true) ↔ frozen B xs := by
  unfold frozen
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  cases B.model x.1 <;> simp [Component.locked]

theorem locked_orders {xs : List (J × Bank)} (h : frozen B xs) :
    orders B A s xs = [blocks B (A.setPorts s A.prescription) xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,e⟩ := h x List.mem_cons_self
    specialize ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    rw [orders,ih]
    unfold blocks
    rw [List.flatMap_cons,e]
    rcases x with ⟨j,_|_⟩ <;> rfl

theorem Incidence.order_of (I : W.Incidence P G l r q) (ok : I.Consistent s)
    (xs : List (J × Bank)) : xs.flatMap (Pieces.block P) ∈ orders B A s xs := by
  obtain ⟨_,_,e⟩ := ok
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [orders,List.flatMap_cons]
    refine List.mem_flatMap.mpr ⟨Pieces.block P x,?_,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
    rcases x with ⟨j,b⟩
    change Pieces.block P (j,b) ∈ (B.model j).choices A s b
    cases t : B.model j with
    | frozen k =>
      cases b <;> rw [Component.choices,e j k t] <;> exact List.mem_cons_self
    | chain c =>
      obtain ⟨a,z⟩ := I.chain j c t
      cases b
      · rw [Component.choices,List.mem_singleton,c.ports.2]
        exact List.Perm.eq_singleton (z.block.trans (List.Perm.of_eq c.ports.2))
      · rw [Component.choices,List.mem_singleton,c.ports.1]
        exact List.Perm.eq_singleton (a.block.trans (List.Perm.of_eq c.ports.1))
    | lens c =>
      obtain ⟨a,z⟩ := I.lens j c t
      cases b
      · exact List.mem_permutations.mpr z.block
      · exact List.mem_permutations.mpr a.block

theorem Incidence.reading (I : W.Incidence P G l r q) (ok : I.Consistent s)
    {xs : List (J × Bank)} {ds} (m : ds ∈ readings B A s xs) :
    ∃ (M : Plane E) (b : Series.Branch M) (p : PoleSpec (Dart E)) (a : Place G l r q b p),
      b.d ∈ xs.flatMap (Pieces.block P) ∧ ds = b.darts ++ a.rest := by
  obtain ⟨_,_,e⟩ := ok
  obtain ⟨⟨j,b⟩,hm,hd⟩ := List.mem_filterMap.mp m
  change (B.model j).orderOf A s b = some ds at hd
  cases t : B.model j with
  | chain | lens => cases b <;> simp [t,Component.orderOf] at hd
  | frozen k =>
    cases b
    · rw [t,Component.orderOf,e j k t] at hd
      exact ⟨_,_,_,(I.frozen j k t).2,
        List.mem_flatMap.mpr ⟨_,hm,List.mem_cons_self⟩,(Option.some.inj hd).symm⟩
    · rw [t,Component.orderOf,e j k t] at hd
      exact ⟨_,_,_,(I.frozen j k t).1,
        List.mem_flatMap.mpr ⟨_,hm,List.mem_cons_self⟩,(Option.some.inj hd).symm⟩

end Wiring
end ConvexOrthogonal.Oracle
