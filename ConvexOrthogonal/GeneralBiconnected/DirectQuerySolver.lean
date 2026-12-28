import ConvexOrthogonal.GeneralBiconnected.DirectQueryValue
import ConvexOrthogonal.GeneralBiconnected.DirectFlowSolver

/-! §5.4. One independent network for each fixed request and choice.
Preliminary rejections take no solver steps. For each admitted choice
the result retains the component computation and integral witness. -/
namespace ConvexOrthogonal
open Flow Flow.Network.Direct External Table

namespace Common.Choice
variable {D : Type}

/-- Certificate for one call. The billed time t covers the weak
component tests and the component solves. The two preliminary tests
belong to construction of the network. -/
def DirectAnswer (G : Choice D) (S : Solver) (K : Rounder) (m t : ℕ) (x : Cost) : Prop :=
  G.Indexed ∧ Oracle.flowMin G = x ∧
  Fintype.card (Index.Node G.VertexIx G.CornerIx G.FaceIx) +
    Fintype.card (Index.Arc G.CornerIx) ≤ Oracle.Layout.constant*m ∧
  (¬ G.Admitted ∧ t = 0 ∧ x = none ∨
    G.Admitted ∧ ∃ (I : G.Indices) (r : Option (Index.Arc G.CornerIx → ℤ)),
      Ordered I ∧ I.net.SmallData I.cap I.supply 12 ∧
      Executed I.net I.cap I.supply S K t r ∧ I.Response r x)

variable {G : Choice D} {S : Solver} {K : Rounder} {m t : ℕ}

theorem DirectAnswer.witness {b : ℕ} (h : G.DirectAnswer S K m t (some b)) :
    ∃ (I : G.Indices) (g : Index.Arc G.CornerIx → ℤ),
      Executed I.net I.cap I.supply S K t (some g) ∧ I.Readout g b := by
  rcases h.2.2.2 with ⟨_,_,bad⟩ | ⟨_,I,r,_,_,run,resp⟩
  · contradiction
  rcases resp with ⟨_,_,bad⟩ | ⟨g,c,rfl,eq,out⟩
  · contradiction
  obtain rfl := Option.some.inj eq
  exact ⟨I,g,run,out⟩

theorem DirectAnswer.infeasible (h : G.DirectAnswer S K m t none) :
    ¬ ∃ r, G.Valid r := by
  rintro ⟨r,ok⟩
  obtain ⟨hf,_⟩ := complete h.1 ok
  have none := h.2.1
  rw [Oracle.flowMin,minimum_none] at none
  exact none ⟨_,_,hf,(Int.toNat_of_nonneg (cost_nonneg h.1 hf)).symm⟩

end Common.Choice

namespace Oracle.Layout
open Common
variable {D K E : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E}
  {q : State u v} {s : Requests A.child} {S : Solver} {K' : Rounder}

/-- The size and numerical estimates hold for the same incidence
index as the one supplied to the solver. -/
theorem Indexed.direct_magnitudes (h : A.Indexed q) (fit : Fits A.child s)
    (n : K → ℕ) {m : ℕ} (size : A.Compact m) (I : (A.network q s n).Indices)
    (ok : (A.network q s n).Admitted) :
    Network.excess I.supply ≤ (12000:ℤ)*m ∧
    ∃ c : ℕ, I.net.gamma I.cap = (c:ℝ) ∧ c ≤ 144000*m := by
  obtain ⟨cap,c,hc,bound⟩ := penalty_bounds (query_small_data I ok)
  have := h.direct_size fit n size
  unfold Layout.constant at this
  exact ⟨by omega,c,hc,by omega⟩

/-- Execute this choice with the deterministic solver and integral
rounder of §3.4. The table value is read from the returned flow. -/
theorem Indexed.direct (h : A.Indexed q) (paid : A.PaidRetained)
    (fit : Fits A.child s) (n : K → ℕ) {m : ℕ} (size : A.Compact m)
    (hs : VanDenBrand S) (hk : KangPayor K') :
    ∃ t, (A.network q s n).DirectAnswer S K' m t (flowMin (A.network q s n)) := by
  have size' := h.direct_size fit n size
  have hg := h.network s n
  by_cases ok : (A.network q s n).Admitted
  · obtain ⟨I,ordered⟩ := (h.partitions paid s n).ordered
    have data := query_small_data I ok
    obtain ⟨t,r,run,no,win⟩ := Network.Direct.solve I.net I.cap I.supply S K' hs hk data
    exact ⟨t,hg,rfl,size',.inr ⟨ok,I,r,ordered,data,run,Choice.Index.read_response hg ok no win⟩⟩
  · exact ⟨0,hg,rfl,size',.inl ⟨ok,rfl,Choice.rejected_price hg ok⟩⟩

end Oracle.Layout
end ConvexOrthogonal
