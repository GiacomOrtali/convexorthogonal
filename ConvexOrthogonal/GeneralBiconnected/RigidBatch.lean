import ConvexOrthogonal.GeneralBiconnected.RigidOffers

/-! §5.3. Freeze the children at either pole and those named by C,
then read the unpriced component at every other position. Prove that
the resulting lists have exactly one frozen key per selected child
and exactly the requested lens queries. -/
namespace ConvexOrthogonal.SPQR.RStep
open Mixed Oracle
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {t : PairType}

abbrev FrozenKey (R : RStep D d J) (C : Finset J) := { j : J // j ∈ R.atPole ∨ j ∈ C }

namespace Batch
variable [DecidableEq J] (M : R.Batch X ns all t S) (C : Finset J)

def child (k : R.FrozenKey C) : Child E where
  u := (L (R.wire k.1)).1
  v := (L (R.wire k.1)).2
  portU := M.u k.1
  portV := M.v k.1
  role := R.role t k.1
  family := (X.regions ns all (R.wire k.1)).items

def link (k : R.FrozenKey C) : Link L d (M.child C k).u (M.child C k).v :=
  ⟨R.wire k.1,R.child _,rfl,rfl⟩

noncomputable def model (j : J) : Component S (R.FrozenKey C) E :=
  if h : j ∈ R.atPole ∨ j ∈ C then .frozen ⟨j,h⟩
  else match M.offer j with
  | .chain a .. => .chain a
  | .lens a .. => .lens a.complete

def refs (j : J) : List (LensRef D d) :=
  if j ∈ R.atPole ∨ j ∈ C then []
  else match M.offer j with
  | .chain .. => []
  | .lens a .. => [⟨R.wire j,R.child j,R.role t j,a.graph⟩]

def lenses := R.order.keys.flatMap (M.refs C)

noncomputable def bundle : Bundle J S (R.FrozenKey C) E :=
  ⟨R.order.keys,M.model C,M.before,M.owner⟩

theorem frozen (j : J) (k : R.FrozenKey C) :
    M.model C j = .frozen k ↔ k.1 = j := by
  constructor
  · unfold model
    split
    · intro h
      cases h
      rfl
    cases M.offer j <;> simp
  rintro rfl
  rw [model,dite_eq_left k.2]

theorem locked (j : J) : (M.model C j).locked ↔ j ∈ R.atPole ∨ j ∈ C := by
  unfold model
  split
  · exact iff_of_true rfl (by assumption)
  cases M.offer j <;> exact iff_of_false Bool.false_ne_true (by assumption)

theorem chain (j : J) (a : ChainData S E) (e : M.model C j = .chain a) :
    (L (R.wire j)).1 = a.u ∧ (L (R.wire j)).2 = a.v ∧
    ∃ G, SameCut a.path.graph G ∧ X.regions ns all (R.wire j) G a.path.left a.path.right := by
  unfold model at e
  split at e
  · contradiction
  generalize M.offer j = z at e
  cases z with
  | chain b u v _ m => cases e; exact ⟨u.symm,v.symm,m⟩
  | lens => cases e

theorem lens (j : J) (a : LensData S E) (e : M.model C j = .lens a) :
    a.fee = a.query.witness ∧ ∃ r ∈ M.lenses C, r.wire = R.wire j ∧
      r.base = a.graph ∧ (L r.wire).1 = a.u ∧ (L r.wire).2 = a.v := by
  unfold model at e
  split at e
  · contradiction
  next h =>
    generalize hm : M.offer j = z at e
    cases z with
    | chain => cases e
    | lens x u v =>
      cases e
      refine ⟨rfl,⟨R.wire j,R.child j,R.role t j,x.graph⟩,
        List.mem_flatMap.mpr ⟨j,R.order.all _,?_⟩,rfl,rfl,u.symm,v.symm⟩
      rw [refs,ite_eq_right h,hm]
      exact List.mem_cons_self

theorem lensAt (r : LensRef D d) (m : r ∈ M.lenses C) :
    (Lens.NonChain r.base ∧ ∃ l s, X.regions ns all r.wire r.base l s) ∧
    External.PertinentOrders r.base X ns all r.wire ∧
    ∃ j a, M.model C j = .lens a ∧ r.base = a.graph ∧
      (L r.wire).1 = a.u ∧ (L r.wire).2 = a.v := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp m
  unfold refs at hj
  split at hj
  · contradiction
  next h =>
    generalize hm : M.offer j = z at hj
    cases z with
    | chain => exact (List.not_mem_nil hj).elim
    | lens a u v _ used orders =>
      obtain rfl := List.mem_singleton.mp hj
      refine ⟨used,orders,j,a.complete,?_,rfl,u.symm,v.symm⟩
      rw [model,dite_eq_right h,hm]

theorem requests : (R.order.keys.flatMap (fun j => (M.model C j).requests)) =
    (M.lenses C).map (LensRef.query L) := by
  rw [lenses,List.map_flatMap]
  apply congrArg (fun f => R.order.keys.flatMap f)
  funext j
  unfold model refs
  split
  · rfl
  next h =>
    cases M.offer j with
    | chain => rfl
    | lens a u v =>
      change [LensQuery.mk a.graph a.u a.v] =
        [LensQuery.mk a.graph (L (R.wire j)).1 (L (R.wire j)).2]
      rw [u,v]

noncomputable def keys := R.order.keys.flatMap (fun j => (M.model C j).key)

theorem allKeys (k : R.FrozenKey C) : k ∈ M.keys C := by
  refine List.mem_flatMap.mpr ⟨k.1,R.order.all _,?_⟩
  rw [(M.frozen C _ k).mpr rfl]
  exact List.mem_cons_self

theorem nodupKeys : (M.keys C).Nodup := by
  suffices ∀ xs : List J, xs.Nodup → (xs.flatMap (fun j => (M.model C j).key)).Nodup from
    this _ R.order.nodup
  intro xs h
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨out,h⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    cases e : M.model C x with
    | chain | lens => simpa [Component.key] using ih h
    | frozen k =>
      refine List.nodup_cons.mpr ⟨?_,ih h⟩
      intro hk
      obtain ⟨j,m,hj⟩ := List.mem_flatMap.mp hk
      generalize eq : M.model C j = z at hj
      cases z with
      | chain | lens => exact (List.not_mem_nil hj).elim
      | frozen l =>
        obtain rfl := List.mem_singleton.mp hj
        have := ((M.frozen C _ _).mp e).symm.trans ((M.frozen C _ _).mp eq)
        exact out (this.symm ▸ m)

end Batch
end ConvexOrthogonal.SPQR.RStep
