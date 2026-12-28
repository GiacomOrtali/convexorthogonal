module

public import ConvexOrthogonal.GeneralBiconnected.Push
public import ConvexOrthogonal.External.ShortestPaths
import Mathlib.Data.Finset.Max

/-!
# Local flow repair: correctness and number of augmentations

§5.4, `le:local-flow-repair`. We keep the cost of the shortest-path
routine and of the other operations separate from the iteration bound.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A]
variable (N : Network V A) (u : A → ℤ) (b : V → ℤ)

def amount (f : A → ℤ) (s t : V) (p : List (Move A)) :=
  bottleneck u f p (min (N.deficit b f s) (-N.deficit b f t))

/-- Steps 2 and 3. Neither optimality nor progress is required by the
definition of a transition. Ties are arbitrary. -/
def Step (f : A → ℤ) (π : V → ℝ) (g : A → ℤ) (ψ : V → ℝ) : Prop :=
  ∃ s t δ p,
    0 < N.deficit b f s ∧ N.deficit b f t < 0 ∧ N.Reaches u f s t ∧
    N.Distances u f π s δ ∧
    (∀ y, N.Reaches u f s y → N.deficit b f y < 0 → δ t ≤ δ y) ∧
    N.Walk u f s t p ∧ N.distance π p = δ t ∧ (p.map Prod.fst).Nodup ∧
    g = push f (N.amount u b f s t p) p ∧ ψ = (fun x => π x + N.shift u f s t δ x)

inductive Run : (A → ℤ) → (V → ℝ) → (A → ℤ) → (V → ℝ) → ℕ → Prop
  | stop {f π} : (∀ x, N.deficit b f x = 0) → Run f π f π 0
  | next {f π g ψ r η n} :
      N.Step u b f π g ψ → Run g ψ r η n → Run f π r η (n+1)

variable {N u b} {v f g : A → ℤ} {π ψ : V → ℝ} [Fintype V]

theorem Step.progress (step : N.Step u b f π g ψ) (hf : Bounds u f)
    (hp : N.Potential u f π) :
    Bounds u g ∧ N.Potential u g ψ ∧ excess (N.deficit b g) < excess (N.deficit b f) := by
  obtain ⟨s,t,δ,p,hs,ht,hr,hd,_,walk,short,simple,rfl,rfl⟩ := step
  have hcap : 0 < min (N.deficit b f s) (-N.deficit b f t) := by omega
  obtain ⟨hk, hle, bound⟩ := walk.bottleneck_spec _ hcap
  have tight := hd.tight hp hr walk short
  obtain ⟨hg, hψ⟩ := push_spec hf (hd.update hp t) hk bound tight simple
  refine ⟨hg, hψ, ?_⟩
  change excess (N.deficit b (push f (bottleneck _ _ _ _) p)) < _
  rw [walk.excess_push hk (le_trans hle (min_le_left _ _)) (le_trans hle (min_le_right _ _))]
  omega

theorem step_exists (solver : N.ShortestPaths u) (feas : ∃ r, N.RealFeasible u b r)
    (hf : Bounds u f) (hp : N.Potential u f π) {s : V} (hs : 0 < N.deficit b f s) :
    ∃ g ψ, N.Step u b f π g ψ := by
  classical
  obtain ⟨r, hr⟩ := feas
  obtain ⟨x, hx, hn⟩ := reachable_deficit hf hr hs
  obtain ⟨δ, hd, paths⟩ := solver f π s hf hp
  let T := Finset.univ.filter (fun y => N.Reaches u f s y ∧ N.deficit b f y < 0)
  have mem (y : V) : y ∈ T ↔ N.Reaches u f s y ∧ N.deficit b f y < 0 := by simp [T]
  obtain ⟨t, hmem, best⟩ := Finset.exists_max_image T (fun y => -δ y)
    ⟨x, (mem x).mpr ⟨hx, hn⟩⟩
  obtain ⟨ht, hneg⟩ := (mem t).mp hmem
  obtain ⟨p, walk, eq, simple⟩ := paths t ht
  exact ⟨_, _, s, t, δ, p, hs, hneg, ht, hd,
    fun y hy h => neg_le_neg_iff.mp (best _ ((mem y).mpr ⟨hy, h⟩)),
    walk, eq, simple, rfl, rfl⟩

omit [DecidableEq A] in
theorem stop_of_nonpositive (feas : ∃ r, N.RealFeasible u b r)
    (h : ∀ x, N.deficit b f x ≤ 0) : ∀ x, N.deficit b f x = 0 := by
  obtain ⟨r, hr⟩ := feas
  have hzero : (∑ x, b x) = 0 := by
    have := N.sum_div r
    simp_rw [hr.2] at this
    exact_mod_cast this
  have hn : (∑ x, -N.deficit b f x) = 0 := by
    simp [deficit, Finset.sum_sub_distrib, hzero, sum_div]
  intro x
  have bound : -N.deficit b f x ≤ ∑ y, -N.deficit b f y :=
    Finset.single_le_sum (f := fun y => -N.deficit b f y)
      (fun y _ => neg_nonneg.mpr (h y)) (Finset.mem_univ x)
  rw [hn] at bound
  exact le_antisymm (h x) (neg_nonpos.mp bound)

/-- Every step preserves the certificate, independently of tie breaking. -/
theorem Run.correct {r : A → ℤ} {η : V → ℝ} {n : ℕ} (run : N.Run u b f π r η n)
    (hf : Bounds u f) (hp : N.Potential u f π) :
    N.Optimal u b r ∧ N.Potential u r η ∧ (n : ℤ) ≤ excess (N.deficit b f) := by
  induction run with
  | stop h =>
    have bal := fun x => (sub_eq_zero.mp (h x)).symm
    exact ⟨optimal_of_potential ⟨hf, bal⟩ hp, hp,
      Finset.sum_nonneg (fun _ _ => le_max_right _ _)⟩
  | next step _ ih =>
    obtain ⟨hg, hψ, drop⟩ := step.progress hf hp
    obtain ⟨opt, cert, bound⟩ := ih hg hψ
    exact ⟨opt, cert, by omega⟩

theorem run_exists {f : A → ℤ} {π : V → ℝ}
    (solver : N.ShortestPaths u) (feas : ∃ r, N.RealFeasible u b r)
    (hf : Bounds u f) (hp : N.Potential u f π) :
    ∃ r η n, N.Run u b f π r η n := by
  by_cases h : ∃ s, 0 < N.deficit b f s
  · obtain ⟨s, hs⟩ := h
    obtain ⟨g, ψ, step⟩ := step_exists solver feas hf hp hs
    obtain ⟨hg, hψ, drop⟩ := step.progress hf hp
    have hn : 0 ≤ excess (N.deficit b g) := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    obtain ⟨r, η, n, run⟩ := run_exists solver feas hg hψ
    exact ⟨_, _, n+1, .next step run⟩
  · have hs := stop_of_nonpositive (f := f) feas
      (fun x => le_of_not_gt (fun hx => h ⟨x, hx⟩))
    exact ⟨_, _, 0, .stop hs⟩
termination_by (excess (N.deficit b f)).toNat
decreasing_by omega

/-- `le:local-flow-repair`: correctness, optimality and the Δ bound on
augmentations. The old potential already certifies old optimality. -/
theorem repair (hf : N.Feasible u b f) (hp : N.Potential u f π)
    {c : V → ℤ} (feas : ∃ r, N.RealFeasible v c r) (solver : N.ShortestPaths v) :
    ∃ r η n, N.Run v c (N.adjust v f π) π r η n ∧
      N.Optimal v c r ∧ N.Potential v r η ∧ (n : ℤ) ≤ delta u v b c := by
  have hv (e) : 0 ≤ v e := by
    obtain ⟨g, hg⟩ := feas
    exact_mod_cast le_trans (hg.1 e).1 (hg.1 e).2
  obtain ⟨hg, hπ, _⟩ := adjust_spec hf.1 hp hv
  obtain ⟨r, η, n, run⟩ := run_exists solver feas hg hπ
  obtain ⟨opt, cert, bound⟩ := run.correct hg hπ
  exact ⟨_, _, _, run, opt, cert, le_trans bound (initial_excess hf hp hv c)⟩

end ConvexOrthogonal.Flow.Network
