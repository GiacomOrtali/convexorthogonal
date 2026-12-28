import ConvexOrthogonal.GeneralBiconnected.OracleProjection
import ConvexOrthogonal.GeneralBiconnected.OracleEnumeration
import ConvexOrthogonal.GeneralBiconnected.OracleScan

/-! §5.3, le:compatible-R-oracle, network optimization. Integral
optimal flows, including the ones extracted from augmented networks,
supply the minimum used by the frozen-state enumeration. A fixed
non-flat slot on a masked row is rejected by the preliminary check. -/
namespace ConvexOrthogonal
open Flow Table

namespace Common.Choice
variable {D V C F : Type} {G : Choice D}

theorem cost_nonneg (hg : G.Indexed) {f} (h : G.Feasible f) : 0 ≤ G.cost f := by
  have le := (sound hg h).2
  rw [bends,Oracle.Layout.charge_eq] at le
  omega

namespace Index
variable (I : G.Index V C F) [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]

noncomputable def optimalPrice : Cost :=
  minimum (fun b => ∃ g, I.net.Optimal I.cap I.supply g ∧
    I.net.value (lift g) + (G.offset : ℝ) = (b : ℝ))

theorem optimum_value {g} (hg : G.Indexed) (hc : G.Clean)
    (h : I.net.Optimal I.cap I.supply g) :
    ∃ (f : D → Angular) (b : Nat), G.Feasible f ∧ G.cost f = (b : Int) ∧
      I.net.value (lift g) + (G.offset : ℝ) = (b : ℝ) ∧
      Oracle.flowMin G = some b ∧ I.optimalPrice = some b := by
  obtain ⟨f,feas,price,lower⟩ := I.project_optimal hg hc h
  have nonneg := cost_nonneg hg feas
  let b := (G.cost f).toNat
  have eq : G.cost f = (b : Int) := (Int.toNat_of_nonneg nonneg).symm
  have eb : I.net.value (lift g) + (G.offset : ℝ) = (b : ℝ) := by
    rw [price,eq,Int.cast_natCast]
  refine ⟨f,b,feas,eq,eb,minimum_some.mpr ⟨⟨f,feas,eq⟩,?_⟩,
    minimum_some.mpr ⟨⟨g,h,eb⟩,?_⟩⟩
  · rintro c ⟨u,hu,eu⟩
    have := lower u hu
    omega
  · rintro c ⟨g',hg',ec⟩
    have le : (b : ℝ) ≤ (c : ℝ) := by
      rw [← eb,← ec]
      exact add_le_add_left (h.2 _ hg'.1.real) _
    exact_mod_cast le

variable [Fintype V] [Fintype F]

theorem real_feasible_iff (hg : G.Indexed) (hc : G.Clean) :
    (∃ g, I.net.RealFeasible I.cap I.supply g) ↔ ∃ f, G.Feasible f := by
  constructor
  · intro h
    obtain ⟨g,_,opt,_⟩ := Network.integral_optimum h
    obtain ⟨f,feas,_⟩ := I.project_flow hg hc opt.1
    exact ⟨f,feas⟩
  · rintro ⟨f,feas⟩
    obtain ⟨_,_,_,_,flow⟩ := (I.feasible_iff hg f).mp feas
    exact ⟨_,flow.real⟩

theorem price_correct (hg : G.Indexed) (hc : G.Clean) :
    I.optimalPrice = Oracle.flowMin G := by
  by_cases h : ∃ g, I.net.RealFeasible I.cap I.supply g
  · obtain ⟨g,_,opt,_⟩ := Network.integral_optimum h
    obtain ⟨_,_,_,_,_,eq,ep⟩ := I.optimum_value hg hc opt
    exact ep.trans eq.symm
  · have none : I.optimalPrice = none :=
      minimum_none.mpr (fun ⟨_,g,hg,_⟩ => h ⟨_,hg.1.real⟩)
    rw [none,eq_comm,Oracle.flowMin,minimum_none]
    exact fun ⟨_,f,hf,_⟩ => h ((I.real_feasible_iff hg hc).mpr ⟨f,hf⟩)

/-- The artificial network can use the uniform upper bounds on
capacities from the common network, including for currently absent arcs. -/
theorem augmented_decision {A : Type} [Fintype A] {H : Network (Node V C F) A}
    (hg : G.Indexed) (hc : G.Clean) (conn : H.Connected)
    (bal : ∑ x, I.supply x = 0)
    {B : Int} (ex : Network.excess I.supply ≤ B)
    {U : Arc C → Int} (upper : ∀ a, I.cap a ≤ U a)
    (price : ∀ e, H.cost e = I.net.gamma U + 1) :
    (∃ f g, I.net.AugOptimal H I.cap B I.supply f g) ∧
      ∀ f g, I.net.AugOptimal H I.cap B I.supply f g →
        ((∀ e, g e = 0) ∧ ∃ (a : D → Angular) (b : Nat),
          G.Feasible a ∧ G.cost a = (b : Int) ∧
          I.net.value (lift f) + (G.offset : ℝ) = (b : ℝ) ∧
          Oracle.flowMin G = some b ∧ I.optimalPrice = some b) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ a, G.Feasible a) := by
  obtain ⟨existsOpt,decision⟩ := Network.augmented_decision I.net conn bal ex
    I.nonnegative_capacity I.nonnegative_cost upper price
  refine ⟨existsOpt,fun f g h => ?_⟩
  rcases decision f g h with ⟨none,opt⟩ | ⟨used,no⟩
  · exact .inl ⟨none,I.optimum_value hg hc opt⟩
  · exact .inr ⟨used,mt (I.real_feasible_iff hg hc).mpr no⟩

end Index

/-- Mathematical value of one call to the integral solver. -/
noncomputable def solve (G : Common.Choice D) : Cost := by
  classical
  exact if h : G.Partitions ∧ G.Clean then (Classical.choice h.1.hasIndex).optimalPrice else none

theorem solve_correct (hg : G.Indexed) (part : G.Partitions) :
    G.solve = Oracle.flowMin G := by
  unfold solve
  split
  · rename_i h; exact Index.price_correct _ hg h.2
  · rename_i no
    rw [eq_comm,Oracle.flowMin,minimum_none]
    exact fun ⟨_,f,hf,_⟩ => no ⟨part,((split_feasible G f).mp hf).1⟩

end Common.Choice

namespace Oracle.Layout
variable {E D K : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E} {q : State u v}

def PaidRetained (A : Layout D K E) :=
  ∀ z ∈ A.paid, (A.prescription z.1).corner ≠ none ∧ (A.prescription z.2).corner ≠ none

theorem minimizes (h : A.Indexed q) (paid : A.PaidRetained) :
    A.Minimizes q Common.Choice.solve :=
  fun s n _ => Common.Choice.solve_correct (h.network s n) (h.partitions paid s n)

variable [DecidableEq E] [DecidableEq K] {M : Messages A.child}

theorem solve_correct (h : A.Indexed q) (paid : A.PaidRetained)
    (ok : Correct A.child M) :
    A.scan q h.all M Common.Choice.solve = A.witnessCost q :=
  scan_correct h ok (minimizes h paid)

theorem materialized (h : A.Indexed q) (paid : A.PaidRetained)
    (ok : Correct A.child M) :
    A.scan q h.all (fun k => Rows.read (Rows.write true (M k))) Common.Choice.solve =
      A.witnessCost q := solve_correct h paid ok.materialize

end Oracle.Layout
end ConvexOrthogonal
