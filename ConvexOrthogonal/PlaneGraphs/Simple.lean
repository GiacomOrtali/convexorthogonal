import ConvexOrthogonal.PlaneGraphs.Fractional

/-!
# Supplying a simple graph to the solver (§3.4)

Every directed arc gets its own vertex of supply zero. The first
half carries all the cost. The two capacities are equal and the
intermediate divergence enforces equality of the two flows.
-/
namespace ConvexOrthogonal.Flow.Network
variable {V A : Type} (N : Network V A)

def Loopless := ∀ a, N.src a ≠ N.dst a

/-- Even after ignoring orientations, no two arcs give the same edge. -/
def Simple := N.Loopless ∧
  (∀ a b, N.src a = N.src b → N.dst a = N.dst b → a = b) ∧
  (∀ a b, N.src a = N.dst b → N.dst a ≠ N.src b)

def subdivide : Network (V ⊕ A) (A ⊕ A) where
  src := Sum.elim (Sum.inl ∘ N.src) Sum.inr
  dst := Sum.elim Sum.inr (Sum.inl ∘ N.dst)
  cost := Sum.elim N.cost (fun _ => 0)

def duplicate {K : Type} (f : A → K) := Sum.elim f f
def zeroExtend (A : Type) (b : V → ℤ) := Sum.elim b (fun _ : A => 0)

variable {N}

theorem Loopless.simple (h : N.Loopless) : N.subdivide.Simple := by
  refine ⟨?_,?_,?_⟩
  · rintro (a|a) <;> simp [subdivide]
  · rintro (a|a) (b|b) <;> simp [subdivide]
    grind
  · rintro (a|a) (b|b) <;> simp [subdivide]
    · rintro e rfl
      exact h _ e
    · rintro rfl e
      exact h _ e.symm

variable [Fintype A]

theorem subdivide_size [Fintype V] :
    Fintype.card (V ⊕ A) = Fintype.card V + Fintype.card A ∧
    Fintype.card (A ⊕ A) = 2 * Fintype.card A := by simp [two_mul]

theorem subdivide_value (N : Network V A) (f : A → ℝ) :
    N.subdivide.value (duplicate f) = N.value f := by
  rw [value,Fintype.sum_sum_type]
  simp [subdivide,duplicate,value]

variable [DecidableEq V] [DecidableEq A]

theorem subdivide_old {K : Type} [AddCommGroup K] (f : A → K) (x : V) :
    N.subdivide.div (duplicate f) (.inl x) = N.div f x := by
  rw [div,Fintype.sum_sum_type]
  simp [subdivide,duplicate,div,Finset.sum_add_distrib,sub_eq_add_neg]

theorem subdivide_new {K : Type} [AddCommGroup K] (f : A ⊕ A → K) (a : A) :
    N.subdivide.div f (.inr a) = f (.inr a) - f (.inl a) := by
  rw [div,Fintype.sum_sum_type]
  simp [subdivide,sub_eq_add_neg,add_comm]

theorem subdivide_equal {K : Type} [AddCommGroup K] {f : A ⊕ A → K}
    (zero : ∀ a, N.subdivide.div f (.inr a) = 0) : f = duplicate (f ∘ Sum.inl) := by
  funext x
  rcases x with a | a
  · rfl
  · specialize zero a
    rw [subdivide_new] at zero
    exact sub_eq_zero.mp zero

variable {u : A → ℤ} {b : V → ℤ}

theorem subdivide_feasible (f : A → ℤ) :
    N.subdivide.Feasible (duplicate u) (zeroExtend A b) (duplicate f) ↔
      N.Feasible u b f := by
  simp [Feasible,Bounds,Sum.forall,subdivide_old,subdivide_new,zeroExtend]
  simp [duplicate]

theorem subdivide_real (f : A → ℝ) :
    N.subdivide.RealFeasible (duplicate u) (zeroExtend A b) (duplicate f) ↔
      N.RealFeasible u b f := by
  simp [RealFeasible,Sum.forall,subdivide_old,subdivide_new,zeroExtend]
  simp [duplicate]

theorem real_optimal_simple (r : A → ℝ) :
    N.subdivide.RealOptimal (duplicate u) (zeroExtend A b) (duplicate r) ↔
      N.RealOptimal u b r := by
  rw [RealOptimal,subdivide_real,subdivide_value,RealOptimal]
  constructor
  · rintro ⟨h,cmp⟩
    refine ⟨h,fun s hs => ?_⟩
    simpa [subdivide_value] using cmp (duplicate s) ((subdivide_real _).mpr hs)
  · rintro ⟨h,cmp⟩
    refine ⟨h,fun s hs => ?_⟩
    have eq := subdivide_equal (N := N) (f := s) (fun a => by rw [hs.2]; simp [zeroExtend])
    rw [eq,subdivide_value]
    rw [eq,subdivide_real] at hs
    exact cmp _ hs

theorem recover_simple {s : A ⊕ A → ℝ}
    (h : N.subdivide.RealOptimal (duplicate u) (zeroExtend A b) s) :
    N.RealOptimal u b (s ∘ Sum.inl) ∧ N.subdivide.value s = N.value (s ∘ Sum.inl) := by
  have eq := subdivide_equal (N := N) (f := s) (fun a => by rw [h.1.2]; simp [zeroExtend])
  rw [eq,real_optimal_simple] at h
  exact ⟨h,(congrArg N.subdivide.value eq).trans (subdivide_value _ _)⟩

theorem optimal_simple (f : A → ℤ) :
    N.subdivide.Optimal (duplicate u) (zeroExtend A b) (duplicate f) ↔ N.Optimal u b f := by
  have eq : lift (duplicate f) = duplicate (lift f) := by funext a; cases a <;> rfl
  rw [Optimal,subdivide_feasible,eq,subdivide_value,Optimal]
  constructor
  · rintro ⟨h,cmp⟩
    refine ⟨h,fun s hs => ?_⟩
    simpa [subdivide_value] using cmp (duplicate s) ((subdivide_real _).mpr hs)
  · rintro ⟨h,cmp⟩
    refine ⟨h,fun s hs => ?_⟩
    have ew := subdivide_equal (N := N) (f := s) (fun a => by rw [hs.2]; simp [zeroExtend])
    rw [ew,subdivide_value]
    rw [ew,subdivide_real] at hs
    exact cmp _ hs

end ConvexOrthogonal.Flow.Network
