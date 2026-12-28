import ConvexOrthogonal.PlaneGraphs.Spanning

/-!
# Vertex identification and deletion of loops (§6)

The vertex map and the deleted arcs are explicit. Divergence adds
over fibres of the vertex map. Deleting a resulting loop of cost
zero has no effect on that sum or on the objective.
-/
namespace ConvexOrthogonal.Flow.Network
variable {V W A : Type} (N : Network V A) (p : V → W) (keep : A → Prop)

def collapse : Network W {a // keep a} where
  src a := p (N.src a.val)
  dst a := p (N.dst a.val)
  cost a := N.cost a.val

def DeletesLoops := ∀ a, ¬keep a → p (N.src a) = p (N.dst a)

theorem collapse_joined (skip : N.DeletesLoops p keep) (onto : Function.Surjective p)
    (conn : ∀ x y, N.Joined x y) (u v : W) : (N.collapse p keep).Joined u v := by
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  induction conn x y with
  | rel x y h =>
    obtain ⟨a,rfl,rfl⟩ := h
    by_cases ha : keep a
    · exact .rel _ _ ⟨⟨a,ha⟩,rfl,rfl⟩
    · rw [skip _ ha]
      exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

variable [DecidablePred keep]

def fill (g : {a // keep a} → ℤ) (a : A) :=
  if h : keep a then g ⟨a,h⟩ else 0

theorem fill_bounds {u : A → ℤ} {g : {a // keep a} → ℤ}
    (hu : ∀ a, 0 ≤ u a) (hg : Bounds (u ∘ Subtype.val) g) : Bounds u (fill keep g) := by
  intro a
  unfold fill
  split
  next h => exact hg ⟨a,h⟩
  next => exact ⟨le_rfl,hu a⟩

@[simp] theorem restrict_fill (g : {a // keep a} → ℤ) : fill keep g ∘ Subtype.val = g := by
  funext a
  simp [fill,a.property]

variable [Fintype A]

private theorem restrict_sum {K : Type} [AddCommMonoid K] (f : A → K)
    (hz : ∀ a, ¬keep a → f a = 0) : (∑ a : {a // keep a}, f a.val) = ∑ a, f a := by
  have eq (a : A) : a ∈ Finset.univ.filter keep ↔ keep a := by simp
  rw [← Finset.sum_subtype _ eq]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => hz a (mt (eq a).mpr ha)

theorem collapse_value (zero : ∀ a, ¬keep a → N.cost a = 0) (f : A → ℤ) :
    (N.collapse p keep).value (lift (f ∘ Subtype.val)) = N.value (lift f) := by
  exact restrict_sum keep (fun a => N.cost a * lift f a)
    (fun a h => by rw [zero a h, zero_mul])

variable [DecidableEq W] [Fintype V]

def aggregate (p : V → W) (d : V → ℤ) (y : W) :=
  ∑ x, if p x = y then d x else 0

theorem aggregate_sum [Fintype W] (d : V → ℤ) : ∑ y, aggregate p d y = ∑ x, d x := by
  unfold aggregate
  rw [Finset.sum_comm]
  simp

variable [DecidableEq V]

theorem collapse_div (skip : N.DeletesLoops p keep) (f : A → ℤ) (y : W) :
    (N.collapse p keep).div (f ∘ Subtype.val) y = aggregate p (N.div f) y := by
  let g (a : A) := (if p (N.src a) = y then f a else 0) -
    (if p (N.dst a) = y then f a else 0)
  change (∑ a : {a // keep a}, g a.val) = _
  rw [restrict_sum keep g (by intro a ha; simp [g,skip a ha])]
  rw [aggregate,← Finset.sum_filter]
  simp only [div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [g,Finset.sum_sub_distrib]

end ConvexOrthogonal.Flow.Network
