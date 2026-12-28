import ConvexOrthogonal.GeneralBiconnected.OracleProduct

/-! §5.3, sec:oracle-optimality. The incoming tables may be the
materialized messages with the three-cap restriction. A failed
lookup eliminates that choice. A minimizing flow solver is an explicit
argument, so that different implementations can be used. -/
namespace ConvexOrthogonal.Oracle
open Common Table Plane.Removal
variable {E D K : Type} {u v : PoleSpec (Dart E)}

abbrev Messages (C : K → Child E) := ∀ k, (C k).Request → Cost

def Correct (C : K → Child E) (M : Messages C) : Prop :=
  ∀ k, Closed (Item.table (C k).family) (M k)

theorem Correct.materialize [DecidableEq E] {C : K → Child E}
    {M : Messages C} (h : Correct C M) :
    Correct C (fun k => Rows.read (Rows.write true (M k))) := fun k => Rows.closed (h k)

theorem Correct.fee {C : K → Child E} {M : Messages C} (h : Correct C M)
    {s : Requests C} (fit : Fits C s) (k : K) :
    M k (s k) = (C k).fee (s k) := closed_iff.mp (h k) _ (fit k).2.2.2

noncomputable def flowMin (G : Choice D) : Cost :=
  minimum (fun b => ∃ f, G.Feasible f ∧ G.cost f = (b : Int))

namespace Layout
variable (A : Layout D K E) (q : State u v)

def Minimizes (solve : Choice D → Cost) : Prop :=
  ∀ (s : Requests A.child) (n : K → Nat), Fits A.child s →
    solve (A.network q s n) = flowMin (A.network q s n)

def trial (M : Messages A.child) (solve : Choice D → Cost) (s : Requests A.child) : Cost :=
  if A.keys.all (fun k => (M k (s k)).isSome) then
    solve (A.network q s (fun k => (M k (s k)).getD 0))
  else none

def scan [DecidableEq E] [DecidableEq K] (all : ∀ k, k ∈ A.keys)
    (M : Messages A.child) (solve : Choice D → Cost) : Cost :=
  best (A.assignments all) (A.trial q M solve)

variable {A q} {M : Messages A.child} {solve : Choice D → Cost} {b : Nat}

theorem trial_iff (h : A.Indexed q) (ok : Correct A.child M) (sol : A.Minimizes q solve)
    {s : Requests A.child} (hs : Fits A.child s) :
    Below (A.trial q M solve s) b ↔
      ∃ (n : K → Nat) (f : D → Angular), Priced A.child s n ∧
        (A.network q s n).Feasible f ∧ (A.network q s n).cost f ≤ (b : Int) := by
  let n₀ := fun k => (M k (s k)).getD 0
  unfold trial
  constructor
  · intro test
    split at test
    · rename_i all
      have price : Priced A.child s n₀ := by
        intro k
        have someValue := List.all_eq_true.mp all k (h.all k)
        rw [← ok.fee hs k]
        unfold n₀
        cases e : M k (s k) <;> simp [e] at someValue ⊢
      rw [sol _ _ hs,flowMin,minimum_below] at test
      obtain ⟨m,⟨f,feas,eq⟩,le⟩ := test
      exact ⟨n₀,f,price,feas,by rw [eq]; exact Int.ofNat_le.mpr le⟩
    · simp [Below] at test
  · rintro ⟨n,f,price,feas,le⟩
    have read (k) := (ok.fee hs k).trans (price k)
    have all : A.keys.all (fun k => (M k (s k)).isSome) = true :=
      List.all_eq_true.mpr (fun k _ => by rw [read]; rfl)
    have get : n₀ = n := by funext k; unfold n₀; rw [read]; rfl
    rw [ite_eq_left all]
    change Below (solve (A.network q s n₀)) b
    rw [get,sol _ _ hs,flowMin,minimum_below]
    have := flow_nonneg h feas
    exact ⟨(A.network q s n).cost f |>.toNat,⟨f,feas,by omega⟩,by omega⟩

variable [DecidableEq E] [DecidableEq K]

theorem scan_candidates (h : A.Indexed q) (ok : Correct A.child M)
    (sol : A.Minimizes q solve) : A.scan q h.all M solve = A.candidates q := by
  apply Table.ext
  intro b
  rw [scan,best_iff,candidates,minimum_below]
  constructor
  · rintro ⟨s,mem,below⟩
    have fit := (mem_assignments h s).mp mem
    obtain ⟨n,f,price,feas,le⟩ := (trial_iff h ok sol fit).mp below
    have := flow_nonneg h feas
    exact ⟨(A.network q s n).cost f |>.toNat,⟨s,n,f,fit,price,feas,by omega⟩,by omega⟩
  · rintro ⟨m,⟨s,n,f,fit,price,feas,eq⟩,le⟩
    exact ⟨s,(mem_assignments h s).mpr fit,(trial_iff h ok sol fit).mpr
      ⟨n,f,price,feas,by rw [eq]; exact Int.ofNat_le.mpr le⟩⟩

theorem scan_correct (h : A.Indexed q) (ok : Correct A.child M)
    (sol : A.Minimizes q solve) : A.scan q h.all M solve = A.witnessCost q :=
  (scan_candidates h ok sol).trans (optimum h)

theorem scan_recover (h : A.Indexed q) (ok : Correct A.child M)
    (sol : A.Minimizes q solve) (finite : A.scan q h.all M solve = some b) :
    ∃ (s : Requests A.child) (n : K → Nat) (f : D → Angular),
      s ∈ A.assignments h.all ∧ Priced A.child s n ∧
      (A.network q s n).Feasible f ∧ (A.network q s n).cost f = (b : Int) ∧
      ∃ (z : K → Item E) (t : Requests A.child), Fits A.child t ∧
        (∀ k, (t k).DominatesState (s k)) ∧ Supplies A.child t z ∧
        A.Checks q ((A.network q s n).decode f) (actual z) ∧
        A.realizedCost ((A.network q s n).decode f) z = b ∧ ∀ c, A.Attains q c → b ≤ c := by
  rw [scan_candidates h ok sol] at finite
  obtain ⟨s,n,f,fit,price,feas,eq⟩ := (minimum_some.mp finite).1
  exact ⟨s,n,f,(mem_assignments h s).mpr fit,price,feas,eq,recover h fit price feas eq finite⟩

end Layout
end ConvexOrthogonal.Oracle
