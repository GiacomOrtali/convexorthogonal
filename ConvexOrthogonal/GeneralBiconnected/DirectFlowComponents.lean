import ConvexOrthogonal.PlaneGraphs.RequestFor

/-!
# Weak components of a query-network (§5.4)

Every arc has both ends in a single component. Restriction therefore
preserves the full divergence of every vertex. Conversely component
optima can be assembled without changing any capacity or objective.
-/
namespace ConvexOrthogonal.Flow.Network.Direct
noncomputable section

variable {V A : Type} (N : Network V A)

def classes : Setoid V where
  r := N.Joined
  iseqv := ⟨fun x => .refl x, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

def Part := Quotient (classes N)
instance : DecidableEq (Part N) := Classical.typeDecidableEq _

def part (x : V) : Part N := Quotient.mk (classes N) x
theorem part_surj : Function.Surjective (part N) := fun i => Quotient.exists_rep i

instance [Fintype V] : Fintype (Part N) :=
  Fintype.ofSurjective (part N) (part_surj N)

theorem part_iff (x y : V) : part N x = part N y ↔ N.Joined x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound V (classes N) x y h⟩

def which (a : A) := part N (N.src a)

theorem same (a : A) : part N (N.dst a) = which N a :=
  (part_iff N _ _).mpr (.symm _ _ (.rel _ _ ⟨a,rfl,rfl⟩))

abbrev Nodes (i : Part N) := {x // part N x = i}
abbrev Arcs (i : Part N) := {a // which N a = i}

def piece (i : Part N) : Network (Nodes N i) (Arcs N i) where
  src a := ⟨N.src a.1, a.2⟩
  dst a := ⟨N.dst a.1, (same N _).trans a.2⟩
  cost a := N.cost a.1

theorem connected (i : Part N) (x y : Nodes N i) : (piece N i).Joined x y := by
  have aux {a b : V} (h : N.Joined a b) :
      ∀ ha : part N a = i, ∀ hb : part N b = i, (piece N i).Joined ⟨a,ha⟩ ⟨b,hb⟩ := by
    induction h with
    | rel a b h =>
      obtain ⟨e,rfl,rfl⟩ := h
      exact fun ha _ => .rel _ _ ⟨⟨e,ha⟩,rfl,rfl⟩
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ ih => exact fun ha hb => .symm _ _ (ih hb ha)
    | trans a b c h _ ih jk =>
      intro ha hc
      have hb := ((part_iff N _ _).mpr h).symm.trans ha
      exact .trans _ _ _ (ih ha hb) (jk hb hc)
  exact aux ((part_iff N _ _).mp (x.2.trans y.2.symm)) x.2 y.2

theorem piece_data (i : Part N) {u : A → ℤ} {b : V → ℤ}
    (data : N.SmallData u b 12) :
    (piece N i).SmallData (u ∘ Subtype.val) (b ∘ Subtype.val) 12 :=
  ⟨fun a => data.1 a.1,fun x => data.2 x.1⟩

variable [Fintype V] [Fintype A]

theorem total_size :
    (∑ i : Part N, (Fintype.card (Nodes N i) + Fintype.card (Arcs N i))) =
      Fintype.card V + Fintype.card A := by
  have hv := Fintype.sum_fiberwise (part N) (fun _ => (1 : ℕ))
  have ha := Fintype.sum_fiberwise (which N) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hv ha
  rw [Finset.sum_add_distrib,hv,ha]

theorem total_value (f : A → ℝ) :
    (∑ i : Part N, (piece N i).value (f ∘ Subtype.val)) = N.value f :=
  Fintype.sum_fiberwise (which N) (fun a => N.cost a * f a)

variable [DecidableEq V]
omit [Fintype V] in
theorem piece_div {K : Type} [AddCommGroup K] (i : Part N) (f : A → K)
    (x : Nodes N i) : (piece N i).div (f ∘ Subtype.val) x = N.div f x.val := by
  let term (a : A) :=
    (if N.src a = x.val then f a else 0) - (if N.dst a = x.val then f a else 0)
  have he : (piece N i).div (f ∘ Subtype.val) x = ∑ a : Arcs N i, term a.val := by
    apply Finset.sum_congr rfl
    intro a _
    simp [piece,term,Subtype.ext_iff]
  rw [he,← Finset.sum_subtype (Finset.univ.filter (fun a => which N a = i))
    (p := fun a => which N a = i) (by simp)]
  apply Fintype.sum_subset (f := term)
  intro a hn
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_contra ht
  have left : N.src a ≠ x.val := fun e => ht ((congrArg (part N) e).trans x.2)
  have right : N.dst a ≠ x.val :=
    fun e => ht ((same N a).symm.trans ((congrArg (part N) e).trans x.2))
  simp [term,left,right] at hn

variable {u : A → ℤ} {b : V → ℤ}

omit [Fintype V] in
theorem piece_feasible {f : A → ℤ} (hf : N.Feasible u b f) (i : Part N) :
    (piece N i).Feasible (u ∘ Subtype.val) (b ∘ Subtype.val) (f ∘ Subtype.val) :=
  ⟨fun a => hf.1 a.1, fun x => (piece_div N i f x).trans (hf.2 x.val)⟩

omit [Fintype V] in
theorem piece_real {f : A → ℝ} (hf : N.RealFeasible u b f) (i : Part N) :
    (piece N i).RealFeasible (u ∘ Subtype.val) (b ∘ Subtype.val) (f ∘ Subtype.val) :=
  ⟨fun a => hf.1 a.1, fun x => (piece_div N i f x).trans (hf.2 x.val)⟩

def Balanced (b : V → ℤ) := ∀ i : Part N, (∑ x : Nodes N i, b x.val) = 0

theorem balance_of_feasible {f : A → ℤ} (hf : N.Feasible u b f) : Balanced N b :=
  fun i => (piece_feasible N hf i).sum_zero

def assemble (f : (i : Part N) → Arcs N i → ℤ) (a : A) := f (which N a) ⟨a,rfl⟩

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem assemble_restrict (f : (i : Part N) → Arcs N i → ℤ) (i : Part N) :
    assemble N f ∘ (Subtype.val : Arcs N i → A) = f i := by
  funext a
  obtain ⟨a,rfl⟩ := a
  rfl

theorem assemble_optimal (f : (i : Part N) → Arcs N i → ℤ)
    (hf : ∀ i, (piece N i).Optimal (u ∘ Subtype.val) (b ∘ Subtype.val) (f i)) :
    N.Optimal u b (assemble N f) := by
  refine ⟨⟨fun a => (hf (which N a)).1.1 ⟨a,rfl⟩, ?_⟩, ?_⟩
  · intro x
    let y : Nodes N (part N x) := ⟨x,rfl⟩
    have := piece_div N (part N x) (assemble N f) y
    rw [assemble_restrict] at this
    exact this.symm.trans ((hf _).1.2 y)
  · intro g hg
    rw [← total_value N,← total_value N g]
    apply Finset.sum_le_sum
    intro i _
    change (piece N i).value (lift (assemble N f ∘ Subtype.val)) ≤ _
    rw [assemble_restrict]
    exact (hf i).2 _ (piece_real N hg i)

end
end ConvexOrthogonal.Flow.Network.Direct
