module

public import ConvexOrthogonal.PlaneGraphs.Augmentation
public import ConvexOrthogonal.GeneralBiconnected.Repair

/-!
# Feasibility of the artificial network (§§3.4 and 5.4)

The proof uses only strong connectivity, which holds in particular
for both orientations of a spanning tree. It sends one unit at a time
to prove existence. This is not a complexity bound for constructing
the initial feasible flow.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A E : Type*}

def Connected (N : Network V A) : Prop :=
  ∀ s t, Relation.ReflTransGen (fun x y => ∃ a, N.src a = x ∧ N.dst a = y) s t

theorem Connected.residual {N : Network V A} (h : N.Connected)
    {u f : A → ℤ} (free : ∀ a, f a < u a) (s t : V) :
    N.Reaches u f s t := by
  have conn := h s t
  induction conn with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨a, ha, hb⟩ := step
    exact ih.tail ⟨a, .inl ⟨ha, hb, free a⟩⟩

variable [DecidableEq V] [Fintype V] [Fintype A]

omit [DecidableEq V] in
private theorem all_zero {d : V → ℤ} (hz : ∑ x, d x = 0)
    (hn : ∀ x, 0 ≤ d x) (x) : d x = 0 := by
  have := Finset.single_le_sum (f := d) (fun y _ => hn y) (Finset.mem_univ x)
  exact le_antisymm (hz ▸ this) (hn x)

private theorem route_aux [DecidableEq A] (N : Network V A)
    (conn : N.Connected) (zero : ∀ a, N.cost a = 0)
    (b : V → ℤ) (hb : ∑ x, b x = 0) (B : ℤ)
    (f : A → ℤ) (h : ∀ a, 0 ≤ f a ∧ f a + excess (N.deficit b f) ≤ B) :
    ∃ g, N.Feasible (fun _ => B) b g := by
  have hz : ∑ x, N.deficit b f x = 0 := by
    simp [deficit, Finset.sum_sub_distrib, hb, sum_div]
  by_cases hn : ∀ x, 0 ≤ N.deficit b f x
  · have eq := all_zero hz hn
    have he : excess (N.deficit b f) = 0 := by simp [excess, eq]
    refine ⟨f, fun a => ⟨(h a).1, ?_⟩, fun x => (sub_eq_zero.mp (eq x)).symm⟩
    simpa [he] using (h a).2
  push Not at hn
  obtain ⟨t, ht⟩ := hn
  have pos : ∃ s, 0 < N.deficit b f s := by
    by_contra hneg
    have neg (x) : 0 ≤ -N.deficit b f x :=
      neg_nonneg.mpr (le_of_not_gt (fun he => hneg ⟨x, he⟩))
    have z : ∑ x, -N.deficit b f x = 0 := by rw [Finset.sum_neg_distrib, hz, neg_zero]
    have := all_zero z neg t
    omega
  obtain ⟨s, hs⟩ := pos
  have he : 0 < excess (N.deficit b f) :=
    lt_of_lt_of_le (lt_of_lt_of_le hs (le_max_left _ _))
      (Finset.single_le_sum (f := fun x => max (N.deficit b f x) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ s))
  let u := fun a => f a + 1
  have reach := conn.residual (u := u) (f := f) (fun a => by unfold u; omega) s t
  have hf : Bounds u f := fun a => ⟨(h a).1, by unfold u; omega⟩
  have hp : N.Potential u f (fun _ => 0) := by
    intro a
    simp [reduced, zero]
  obtain ⟨p, walk, simple, _⟩ := exists_shortest hp reach
  have tight (m) (_ : m ∈ p) : N.length (fun _ => 0) m = 0 := by
    simp [length, reduced, zero]
  have bound (m) (hm : m ∈ p) : 1 ≤ room u f m := by
    obtain ⟨hk, _, hle⟩ := walk.bottleneck_spec 1 (by decide)
    have := hle m hm
    omega
  let g := push f 1 p
  have hg : Bounds u g := (push_spec hf hp (k := 1) (by decide) bound tight simple).1
  have drop : excess (N.deficit b g) = excess (N.deficit b f) - 1 :=
    walk.excess_push (k := 1) (by decide) (by omega) (by omega)
  have hg' (a) : 0 ≤ g a ∧ g a + excess (N.deficit b g) ≤ B := by
    have hga := hg a
    unfold u at hga
    have := h a
    omega
  exact route_aux N conn zero b hb B g hg'
termination_by (excess (N.deficit b f)).toNat
decreasing_by
  rw [drop]
  omega

theorem route {N : Network V A} (conn : N.Connected)
    {b : V → ℤ} (hb : ∑ x, b x = 0) {B : ℤ} (hB : excess b ≤ B) :
    ∃ g, N.Feasible (fun _ => B) b g := by
  classical
  let H : Network V A := { N with cost := fun _ => 0 }
  have h0 (a : A) : 0 ≤ (0 : ℤ) ∧ 0 + excess (H.deficit b (fun _ => 0)) ≤ B := by
    have he : H.deficit b (fun _ => 0) = b := by funext x; simp [deficit, div]
    exact ⟨le_rfl, by simpa [he]⟩
  exact route_aux H conn (fun _ => rfl) b hb B (fun _ => 0) h0

/-- Artificial arcs alone can carry all prescribed supplies. -/
theorem augmented_feasible [Fintype E] {N : Network V A} {H : Network V E}
    (conn : H.Connected) {b : V → ℤ} (hb : ∑ x, b x = 0) {B : ℤ} (hB : excess b ≤ B)
    {u : A → ℤ} (hu : ∀ a, 0 ≤ u a) :
    ∃ g, N.Augmented H u B b (fun _ => 0) g := by
  obtain ⟨g, hg, bal⟩ := route conn hb hB
  refine ⟨g, fun a => ⟨le_rfl, hu a⟩, hg, ?_⟩
  intro x
  rw [bal]
  simp [div]

end ConvexOrthogonal.Flow.Network
