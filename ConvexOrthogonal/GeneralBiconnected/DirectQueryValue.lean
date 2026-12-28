import ConvexOrthogonal.GeneralBiconnected.DirectQueryData

/-! §5.4. The integral flow returned for a single discrete choice
yields the angular witness and the price used by the dominance table. -/
namespace ConvexOrthogonal.Common.Choice
open Flow Oracle Table

variable {D V C F : Type} {G : Choice D}

theorem rejected_price (hg : G.Indexed) (h : ¬ G.Admitted) :
    flowMin G = none := by
  rw [flowMin,minimum_none]
  exact fun ⟨_,_,feas,_⟩ => h (feas.admitted hg)

namespace Index
variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]
  {I : G.Index V C F}

/-- On success retain the original integral flow, its projection,
the actual rotations, and the total price including all fixed fees. -/
def Readout (I : G.Index V C F) (g : Arc C → ℤ) (b : ℕ) : Prop :=
  I.net.Optimal I.cap I.supply g ∧
  I.net.value (lift g) + (G.offset : ℝ) = (b : ℝ) ∧
  ∃ (f : D → Angular) (p z : C → ℤ), g = assign (angle f ∘ I.slot) p z ∧
    G.Feasible f ∧ G.cost f = (b : ℤ) ∧
    G.Valid (G.decode f) ∧ G.bends (G.decode f) = (b : ℤ) ∧
    ∀ r, G.Valid r → (b : ℤ) ≤ G.bends r

theorem read_optimum {g : Arc C → ℤ} (hg : G.Indexed) (ok : G.Admitted)
    (opt : I.net.Optimal I.cap I.supply g) :
    ∃ b, flowMin G = some b ∧ I.Readout g b := by
  obtain ⟨_,b,_,_,value,price,_⟩ := I.optimum_value hg ok.1 opt
  obtain ⟨_,clean,h,f,p,z,eq,off,_⟩ := projected_turns ok.1 opt.1
  have feas := (I.feasible_iff hg f).mpr ⟨clean,off,p,z,eq ▸ h⟩
  have same : I.net.value (lift g) + (G.offset : ℝ) = (G.cost f : ℝ) := by
    rw [eq,I.value,sub_add_cancel]
  have cost : G.cost f = (b : ℤ) := by
    have := same.symm.trans value
    exact_mod_cast this
  have least (a) (ha : G.Feasible a) : G.cost f ≤ G.cost a := by
    obtain ⟨g',hg',e⟩ := (I.attainable_iff hg clean _).mpr ⟨a,ha,rfl⟩
    have le : (G.cost f : ℝ) ≤ (G.cost a : ℝ) := by
      rw [← same,← e]
      exact add_le_add_left (opt.2 _ hg'.real) _
    exact_mod_cast le
  have work := Choice.optimum hg feas least
  rw [cost] at work
  exact ⟨b,price,opt,value,f,p,z,eq,feas,cost,work⟩

/-- An empty response distinguishes infeasibility from a finite
optimum of cost zero. -/
def Response (I : G.Index V C F) (r : Option (Arc C → ℤ)) (x : Cost) : Prop :=
  (r = none ∧ (¬ ∃ g, I.net.Feasible I.cap I.supply g) ∧ x = none) ∨
    ∃ g b, r = some g ∧ x = some b ∧ I.Readout g b

theorem read_response {r : Option (Arc C → ℤ)} (hg : G.Indexed) (ok : G.Admitted)
    (no : r = none ↔ ¬ ∃ g, I.net.Feasible I.cap I.supply g)
    (win : ∀ g, r = some g → I.net.Optimal I.cap I.supply g) :
    I.Response r (flowMin G) := by
  cases r with
  | none =>
    refine .inl ⟨rfl,no.mp rfl,?_⟩
    rw [flowMin,minimum_none]
    rintro ⟨_,f,hf,_⟩
    obtain ⟨_,_,_,_,flow⟩ := (I.feasible_iff hg f).mp hf
    exact no.mp rfl ⟨_,flow⟩
  | some g =>
    obtain ⟨b,price,out⟩ := read_optimum hg ok (win g rfl)
    exact .inr ⟨g,b,rfl,price,out⟩

end Index
end ConvexOrthogonal.Common.Choice
