import ConvexOrthogonal.GeneralBiconnected.OracleComponents

/-! §5.3, le:compatible-R-oracle. Restore all children of a fixed
choice simultaneously. The frozen keys, the lens offsets, and the paid
slots partition the cost by explicit list permutations. The resulting
seam uses the real edge owners and the input sectors between blocks. -/

namespace ConvexOrthogonal.Oracle
variable {J D K E : Type} {A : Layout D K E} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} {u v : PoleSpec (Dart E)} {q : State u v}

namespace Component

def key : Component D K E → List K
  | .frozen k => [k]
  | _ => []

def fees : Component D K E → List Nat
  | .lens x => [x.fee]
  | _ => []

def paid : Component D K E → List (D × D)
  | .chain x => x.cells.paid x.path.left.rest.length
  | _ => []

theorem price_eq (m : Component D K E) (r : D → Option Letter) (z : K → Item E) :
    m.price r z = m.fees.sum + (m.key.map (fun k => Item.cost (z k))).sum +
      Layout.charge m.paid r := by
  cases m <;> simp [price,fees,key,paid,Layout.charge]

end Component

structure Bundle (J D K E : Type) where
  keys : List J
  model : J → Component D K E
  before : J × Bank → D
  owner : E → J

namespace Bundle

def sites (B : Bundle J D K E) : Sites J D K :=
  ⟨fun j => (B.model j).material,B.before⟩

/-- The selected components are exactly the ones charged by the
layout. Every real edge retains its original child ownership. -/
structure Indexed (B : Bundle J D K E) (A : Layout D K E) (q : State u v) : Prop where
  unique : B.keys.Nodup
  all : ∀ j, j ∈ B.keys
  ready : ∀ j, (B.model j).Ready A q
  home : ∀ j i, (B.model j).belongs A i → ∀ e ∈ i.1.edges, B.owner e = j
  frozen : (B.keys.flatMap (fun j => (B.model j).key)).Perm A.keys
  fees : (B.keys.flatMap (fun j => (B.model j).fees)).Perm A.lensFees
  paid : (B.keys.flatMap (fun j => (B.model j).paid)).Perm A.paid

structure Real (B : Bundle J D K E) (S : Seam J E) (A : Layout D K E)
    (r : D → Option Letter) (z : K → Item E) : Prop where
  keys : S.keys = B.keys
  owner : S.owner = B.owner
  join : ∀ x, S.join x = r (B.before x)
  installed : ∀ j, (B.model j).Installed A (S.item j)
  sites : B.sites.Real S r z

variable {B : Bundle J D K E} {S : Seam J E}

theorem Real.joins (h : B.Real S A r z) (xs : List (J × Bank)) :
    B.sites.Joins S r xs := fun x _ => h.join x

private theorem price_sum (B : Bundle J D K E) (ks : List J)
    (r : D → Option Letter) (z : K → Item E) :
    (ks.map (fun j => (B.model j).price r z)).sum =
      (ks.flatMap (fun j => (B.model j).fees)).sum +
      ((ks.flatMap (fun j => (B.model j).key)).map (fun k => Item.cost (z k))).sum +
      Layout.charge (ks.flatMap (fun j => (B.model j).paid)) r := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih,Component.price_eq]
    simp only [Layout.charge,List.flatMap_cons,List.map_append,List.sum_append]
    omega

theorem Indexed.cost (idx : B.Indexed A q) (r : D → Option Letter) (z : K → Item E) :
    (B.keys.map (fun j => (B.model j).price r z)).sum = A.realizedCost r z := by
  rw [price_sum,idx.fees.sum_eq,(idx.frozen.map _).sum_eq,Layout.realizedCost,Layout.offset]
  exact congrArg (_ + ·) (idx.paid.map _).sum_eq

/-- Both sides of a component and all of its repeated occurrences use a
single restored representation. No cost or word correspondence is a premise. -/
theorem restore (idx : B.Indexed A q) (ok : A.Local q r z s) :
    ∃ S : Seam J E, B.Real S A r z ∧
      (S.keys.map (fun j => Item.cost (S.item j))).sum = A.realizedCost r z := by
  obtain ⟨item,h⟩ := Classical.axiomOfChoice (fun j => Component.restore (idx.ready j) ok)
  let S : Seam J E := {
    keys := B.keys, item := item, owner := B.owner, join := fun x => r (B.before x)
    home := fun j => idx.home j _ (h j).1.member }
  refine ⟨S,⟨rfl,rfl,fun _ => rfl,fun j => (h j).1,fun j => (h j).2.1⟩,?_⟩
  have eq : (fun j => Item.cost (S.item j)) = fun j => (B.model j).price r z :=
    funext fun j => (h j).2.2
  rw [eq]
  exact idx.cost r z

end Bundle
end ConvexOrthogonal.Oracle
