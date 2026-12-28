import ConvexOrthogonal.GeneralBiconnected.DirectFlow
import ConvexOrthogonal.GeneralBiconnected.DirectFlowComponents

/-!
# Independent query-network solution (§5.4, Step 2.1)

First check every weak component's total balance. For balanced inputs
keep the complete list of actual §3.4 requests. Each nontrivial component
has its own augmentation, deterministic optimization and rounding.
-/
namespace ConvexOrthogonal.Flow.Network.Direct
open External
noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  (N : Network V A) (u : A → ℤ) (b : V → ℤ) (S : Solver) (K : Rounder)

abbrev Batch :=
  (i : Part N) → Local (piece N i) (u ∘ Subtype.val) (b ∘ Subtype.val) S K

variable {N u b S K}

def jobs (L : Batch N u b S K) : List Request :=
  Finset.univ.toList.flatMap (fun i => (L i).calls)

theorem jobs_valid (L : Batch N u b S K) : ∀ P ∈ jobs L, P.Input := by
  intro P hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  exact (L i).valid P hi

private theorem sum_jobs {ι : Type} (f : ι → List Request) (l : List ι) :
    ((l.flatMap f).map Request.m).sum =
      (l.map (fun i => ((f i).map Request.m).sum)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem jobs_size (L : Batch N u b S K) :
    ((jobs L).map Request.m).sum ≤ 8 * (Fintype.card V + Fintype.card A) := by
  rw [jobs,sum_jobs,Finset.sum_map_toList,← total_size N,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (L i).small)

/-- Vertex and incidence scans, request construction, output scans,
and the actual running times of the optimization and rounding calls. -/
def bill (L : Batch N u b S K) : ℕ :=
  3 * (Fintype.card V + 2 * Fintype.card A) +
  2 * ((jobs L).map Request.m).sum +
  ((jobs L).map (fun P => S.steps P + P.roundSteps S K)).sum

inductive Executed (N : Network V A) (u : A → ℤ) (b : V → ℤ)
    (S : Solver) (K : Rounder) : ℕ → Option (A → ℤ) → Prop where
  | discard (h : ¬ Balanced N b) :
      Executed N u b S K (Fintype.card V + 2 * Fintype.card A) none
  | failed (h : Balanced N b) (L : Batch N u b S K)
      (bad : ∃ i, (L i).result = none) : Executed N u b S K (bill L) none
  | ok (h : Balanced N b) (L : Batch N u b S K)
      (f : (i : Part N) → Arcs N i → ℤ) (good : ∀ i, (L i).result = some (f i)) :
      Executed N u b S K (bill L) (some (assemble N f))

variable {t : ℕ} {r : Option (A → ℤ)}

theorem Executed.cost (h : Executed N u b S K t r) :
    ∃ ps : List Request, (∀ P ∈ ps, P.Input) ∧
      (ps.map Request.m).sum ≤ 8 * (Fintype.card V + Fintype.card A) ∧
      t ≤ 100 * (Fintype.card V + Fintype.card A) +
        (ps.map fun P => S.steps P + P.roundSteps S K).sum := by
  cases h with
  | discard => exact ⟨[],by simp,by simp,by simp; omega⟩
  | failed _ L _ | ok _ L _ _ =>
    have hsize := jobs_size L
    exact ⟨jobs L,jobs_valid L,hsize,by unfold bill; omega⟩

theorem Executed.correct (h : Executed N u b S K t r) :
    (r = none ↔ ¬∃ f, N.Feasible u b f) ∧ (∀ f, r = some f → N.Optimal u b f) := by
  cases h with
  | discard bad =>
    exact ⟨⟨fun _ ⟨_,hf⟩ => bad (balance_of_feasible N hf),fun _ => rfl⟩,by simp⟩
  | failed _ L bad =>
    obtain ⟨i,hi⟩ := bad
    exact ⟨⟨fun _ ⟨_,hf⟩ => (L i).reject hi ⟨_,piece_feasible N hf i⟩,fun _ => rfl⟩,by simp⟩
  | ok _ L f good =>
    have opt := assemble_optimal N f (u := u) (b := b)
      (fun i => (L i).optimal _ (good i))
    refine ⟨⟨by simp,fun hn => (hn ⟨_,opt.1⟩).elim⟩, ?_⟩
    intro g hg
    cases hg
    exact opt

theorem solve (N : Network V A) (u : A → ℤ) (b : V → ℤ)
    (S : Solver) (K : Rounder) (hs : VanDenBrand S) (hk : KangPayor K)
    (data : N.SmallData u b 12) :
    ∃ (t : ℕ) (r : Option (A → ℤ)), Executed N u b S K t r ∧
      (r = none ↔ ¬∃ f, N.Feasible u b f) ∧ (∀ f, r = some f → N.Optimal u b f) := by
  classical
  suffices ∃ t r, Executed N u b S K t r by
    obtain ⟨t,r,h⟩ := this
    exact ⟨t,r,h,h.correct⟩
  by_cases hb : Balanced N b
  · let L : Batch N u b S K := fun i =>
      Classical.choice (run_local S K hs hk (piece_data N i data) (hb i) (connected N i))
    by_cases bad : ∃ i, (L i).result = none
    · exact ⟨_,_,.failed hb L bad⟩
    have ok : ∀ i, ∃ f, (L i).result = some f := by
      intro i
      cases h : (L i).result with
      | none => exact (bad ⟨i,h⟩).elim
      | some f => exact ⟨f,rfl⟩
    choose f good using ok
    exact ⟨_,_,.ok hb L f good⟩
  · exact ⟨_,_,.discard hb⟩

end
end ConvexOrthogonal.Flow.Network.Direct
