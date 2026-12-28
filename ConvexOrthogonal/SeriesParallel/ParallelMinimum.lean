import ConvexOrthogonal.SeriesParallel.ParallelTable
import ConvexOrthogonal.SeriesParallel.ParallelEquivalence

/-!
# §4.3, co:parallel. Minimum over all P2 representations

Both children may vary their embeddings and their realizations of a
state. The objective is specified using parent decompositions alone.
The scan takes a minimum over both orders, with infinity for infeasibility.
-/
namespace ConvexOrthogonal.Parallel
open Table Plane.Removal

section
variable {D : Type} [DecidableEq D] {ua va ub vb u v : PoleSpec D}

def bothOrders (A : State ua va → Cost) (B : State ub vb → Cost) (s : State u v) :=
  best [compute A B s,compute B A s] id

theorem bothOrders_below (A : State ua va → Cost) (B : State ub vb → Cost) (s : State u v)
    (n : Nat) :
    Below (bothOrders A B s) n ↔ Below (compute A B s) n ∨ Below (compute B A s) n := by
  rw [bothOrders,best_iff]
  simp [or_and_right,exists_or]

/-- Number of candidate sector tests for the entire table if all triples
of keys and all sector pairs are inspected. The Boolean tests may stop
early. This count excludes the construction of the three key lists. -/
theorem tests_bound (ua va ub vb u v : PoleSpec D) :
    2 * turns.length ^ 2 *
      ((Enumeration.all u v).length * (Enumeration.all ua va).length * (Enumeration.all ub vb).length) ≤
      18 * StateCode.bound ^ 3 := by
  have eq : StateCode.bound ^ 3 = StateCode.bound * StateCode.bound * StateCode.bound := by
    rw [Nat.pow_succ,Nat.pow_two]
  rw [eq]
  exact Nat.mul_le_mul (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Enumeration.length_bound _ _) (Enumeration.length_bound _ _))
      (Enumeration.length_bound _ _))
end

variable {E : Type} [DecidableEq E] {ua va ub vb u v : PoleSpec (Dart E)}

def child (P : Plane E → Prop) (ua : PoleSpec (Dart E)) (a : Item E) :=
  P a.1 ∧ a.2.left.start ∉ ua.inside

noncomputable def orderedCost (P Q : Plane E → Prop) (ua va ub vb : PoleSpec (Dart E))
    (s : State u v) :=
  minimum fun n => ∃ G H, P G ∧ Q H ∧ ParentAt G H ua va ub vb s n

def Attainable (P Q : Plane E → Prop) (ua va ub vb : PoleSpec (Dart E))
    (s : State u v) (n : Nat) : Prop :=
  ∃ G H, P G ∧ Q H ∧ (ParentAt G H ua va ub vb s n ∨ ParentAt H G ub vb ua va s n)

noncomputable def parentCost (P Q : Plane E → Prop) (ua va ub vb : PoleSpec (Dart E))
    (s : State u v) := minimum (Attainable P Q ua va ub vb s)

variable {P Q : Plane E → Prop}
    (disj : ∀ G H, P G → Q H → (G.edges ++ H.edges).Nodup)
    (rg : ∀ G, P G → G.FollowsRotation) (rh : ∀ H, Q H → H.FollowsRotation)

include disj rg rh

/-- One specified order of the children. -/
theorem ordered_minimum (s : State u v) :
    compute (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (child P ua)) (Item.table (child Q ub)) s = orderedCost P Q ua va ub vb s := by
  rw [compute_exact,exactCost,orderedCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨x,y,⟨⟨pg,du⟩,hx⟩,⟨⟨qh,dv⟩,hy⟩,ok⟩,eq⟩
    exact ⟨G,H,pg,qh,(le_25 s n ua va ub vb (disj G H pg qh) (rg G pg) (rh H qh)).mpr
      ⟨p,q,x,y,hx,hy,ok,du,dv,eq⟩⟩
  · rintro ⟨G,H,pg,qh,h⟩
    obtain ⟨p,q,x,y,hx,hy,ok,du,dv,eq⟩ :=
      (le_25 s n ua va ub vb (disj G H pg qh) (rg G pg) (rh H qh)).mp h
    exact ⟨(⟨G,p⟩,⟨H,q⟩),⟨x,y,⟨⟨pg,du⟩,hx⟩,⟨⟨qh,dv⟩,hy⟩,ok⟩,eq⟩

/-- co:parallel for a P2-node. The same child tables are read twice. -/
theorem parallel_minimum (s : State u v) :
    bothOrders (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (child P ua)) (Item.table (child Q ub)) s = parentCost P Q ua va ub vb s := by
  apply Table.ext
  intro b
  have rev (H G) (hq : Q H) (pg : P G) :=
    List.perm_append_comm.nodup (disj G H pg hq)
  rw [bothOrders_below,ordered_minimum disj rg rh,ordered_minimum rev rh rg,
    orderedCost,orderedCost,parentCost,minimum_below,minimum_below,minimum_below]
  constructor
  · rintro (⟨k,⟨G,H,pg,qh,h⟩,le⟩ | ⟨k,⟨H,G,qh,pg,h⟩,le⟩)
    · exact ⟨k,⟨G,H,pg,qh,.inl h⟩,le⟩
    · exact ⟨k,⟨G,H,pg,qh,.inr h⟩,le⟩
  · rintro ⟨k,⟨G,H,pg,qh,h|h⟩,le⟩
    · exact .inl ⟨k,⟨G,H,pg,qh,h⟩,le⟩
    · exact .inr ⟨k,⟨H,G,qh,pg,h⟩,le⟩

theorem infeasible_iff (s : State u v) :
    bothOrders (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (child P ua)) (Item.table (child Q ub)) s = none ↔
      ¬∃ n, Attainable P Q ua va ub vb s n := by
  rw [parallel_minimum disj rg rh,parentCost,minimum_none]

/-- The selected cost is attained by compatible actual child states,
and every parent representation in either order costs at least that much. -/
theorem optimum_iff (s : State u v) (n : Nat) :
    bothOrders (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (child P ua)) (Item.table (child Q ub)) s = some n ↔
    (∃ (G H : Plane E) (p : PartialShape G) (q : PartialShape H)
       (x : State ua va) (y : State ub vb),
      P G ∧ Q H ∧ p.HasState x ∧ q.HasState y ∧ (Accepted x y s ∨ Accepted y x s) ∧
      p.left.start ∉ ua.inside ∧ q.left.start ∉ ub.inside ∧ G.cost p.shape + H.cost q.shape = n) ∧
      ∀ m, Attainable P Q ua va ub vb s m → n ≤ m := by
  rw [parallel_minimum disj rg rh,parentCost,minimum_some]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨G,H,pg,qh,h⟩
    obtain ⟨p,q,x,y,t⟩ :=
      (le_25_orders s n ua va ub vb (disj G H pg qh) (rg G pg) (rh H qh)).mp h
    exact ⟨G,H,p,q,x,y,pg,qh,t⟩
  · rintro ⟨G,H,p,q,x,y,pg,qh,t⟩
    exact ⟨G,H,pg,qh,(le_25_orders s n ua va ub vb (disj G H pg qh) (rg G pg)
      (rh H qh)).mpr ⟨p,q,x,y,t⟩⟩

end ConvexOrthogonal.Parallel
