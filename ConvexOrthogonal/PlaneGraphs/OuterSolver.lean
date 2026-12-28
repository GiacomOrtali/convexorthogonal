import ConvexOrthogonal.PlaneGraphs.OuterSymmetry
import ConvexOrthogonal.PlaneGraphs.SubIndex

/-!
# §3.4, co:14. Passing actual augmented optima to the outer-face scan

The input to each trial is the incidence network of that subdivision,
with the capacity and price of the artificial arcs fixed as in §3.4.
Existence uses Euler and a connected choice of artificial arcs. Correctness
of the penalty test applies to *any* integral optimum of the augmented
network. Indexing and the artificial topology may differ between trials.
-/
namespace ConvexOrthogonal.Plane.Outer
open Flow Layout.Index
variable {E : Type} [DecidableEq E] {G H : Plane E}

abbrev Nodes (H : Plane E) :=
  Node H.subdivision.VertexIx H.subdivision.CornerIx H.subdivision.FaceIx
abbrev Arcs (H : Plane E) := Arc H.subdivision.CornerIx

/-- The angular assignment is read directly from the forward and reverse
flows. Darts outside the index set are immaterial and given zero flows. -/
noncomputable def angles (I : H.subdivision.Indices) (f : Arcs H → ℤ) : AngularFlow E :=
  Function.extend I.name (fun c => ⟨f (.inl c), f (.inr (.inl c))⟩) (fun _ => ⟨0,0⟩)

theorem angles_assign (I : H.subdivision.Indices) (f : Arcs H → ℤ) :
    f = assign (angles I f ∘ I.name) (fun c => f (.inr (.inr (.inl c))))
      (fun c => f (.inr (.inr (.inr c)))) := by
  have he (c) : angles I f (I.name c) = ⟨f (.inl c),f (.inr (.inl c))⟩ :=
    I.unique.extend_apply _ _ c
  funext a
  rcases a with c | c | c | c <;> simp [assign,he]

/-- Passing the artificial-arc test is independent of the chosen embedding. -/
noncomputable def recover (I : H.subdivision.Indices) {k : Nat}
    (f : Arcs H → ℤ) (g : Fin k → ℤ) : Option (AngularFlow E) :=
  if ∀ e, g e = 0 then some (angles I f) else none

/-- One complete invocation of the augmented network solver. -/
def IndexedRun (H : Plane E) (ans : Option (AngularFlow E)) : Prop :=
  ∃ (I : H.subdivision.Indices) (k : Nat) (T : Network (Nodes H) (Fin k)), ∃ f g,
    T.Connected ∧ (∀ e, T.cost e = I.net.gamma I.cap + 1) ∧
    I.net.AugOptimal T I.cap (Network.excess I.supply) I.supply f g ∧
    ans = recover I f g

theorem IndexedRun.correct (part : H.Partitions) (nonempty : H.outer ≠ [])
    (euler : H.vertices.length + H.inner.length = H.edges.length + 1)
    {ans} (run : IndexedRun H ans) :
    Answers (fun a => H.subdivision.Feasible a) H.subdivision.cost ans := by
  obtain ⟨I,_,T,f,g,conn,price,opt,rfl⟩ := run
  have dec := (Network.augmented_decision I.net conn (part.supply I nonempty euler) le_rfl
    I.nonnegative_capacity I.nonnegative_cost (fun _ => le_rfl) price).2 f g opt
  rcases dec with ⟨unused,best⟩ | ⟨used,fail⟩
  · rw [recover, ite_eq_left unused]
    have eq := angles_assign I f
    have valid := best.1
    rw [eq] at valid
    apply Answers.some
    · exact (I.feasible_iff _).mpr ⟨_,_,valid⟩
    · intro a ha
      obtain ⟨p,z,hf⟩ := (I.feasible_iff a).mp ha
      have le := best.2 _ hf.real
      conv_lhs at le => rw [eq]
      rw [I.value,I.value] at le
      exact_mod_cast le
  · rw [recover, ite_eq_right (by obtain ⟨e,he⟩ := used; exact fun h => he (h e))]
    apply Answers.none
    intro a ha
    obtain ⟨_,_,hf⟩ := (I.feasible_iff a).mp ha
    exact fail ⟨_,hf.real⟩

/-- A valid calling convention for every choice of outer walk. -/
def AugmentedSolver (G : Plane E) (solve : Solver E) : Prop :=
  ∀ l ∈ G.outer :: G.inner, IndexedRun (G.trial l) (solve (G.trial l))

/-- The input about the artificial topology is just a supply of connected
directed supports, for example bidirected spanning trees. The cost of the
actual arcs is set separately below. -/
def Supports (G : Plane E) : Prop :=
  ∀ H, (∃ l ∈ G.outer :: G.inner, H = G.trial l) →
    ∃ (k : Nat) (T : Network (Nodes H) (Fin k)), T.Connected

private theorem trial_data (part : G.Partitions)
    (nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {l} (hl : l ∈ G.outer :: G.inner) :
    let H := G.trial l
    H.Partitions ∧ H.outer ≠ [] ∧ H.vertices.length + H.inner.length = H.edges.length + 1 := by
  refine ⟨(part.atFace hl).switch _, ?_, ?_⟩
  · simpa [trial,switch,atFace] using nonempty l hl
  · have eq : ((G.outer :: G.inner).erase l).length = G.inner.length := by
      simpa using (List.perm_cons_erase hl).length_eq.symm
    simpa [trial,switch,atFace,eq] using euler

theorem augmented_solver_exists (part : G.Partitions)
    (nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (support : Supports G) : ∃ solve, AugmentedSolver G solve := by
  classical
  have one (H : Plane E) : ∃ ans, (∃ l ∈ G.outer :: G.inner, H = G.trial l) →
      IndexedRun H ans := by
    by_cases trial : ∃ l ∈ G.outer :: G.inner, H = G.trial l
    · obtain ⟨k,T,conn⟩ := support H trial
      obtain ⟨l,hl,rfl⟩ := trial
      obtain ⟨hp,ne,eu⟩ := trial_data part nonempty euler hl
      obtain ⟨I⟩ := hp.index
      let S : Network (Nodes (G.trial l)) (Fin k) :=
        {T with cost := fun _ => I.net.gamma I.cap + 1}
      have hc : S.Connected := conn
      obtain ⟨f,g,opt⟩ := Network.augmented_optimum I.net hc (hp.supply I ne eu) le_rfl
        I.nonnegative_capacity
      exact ⟨recover I f g,fun _ => ⟨I,k,S,f,g,hc,fun _ => rfl,opt,rfl⟩⟩
    · exact ⟨none, fun h => False.elim (trial h)⟩
  exact ⟨fun H => Classical.choose (one H),
    fun l hl => Classical.choose_spec (one _) ⟨l,hl,rfl⟩⟩

theorem AugmentedSolver.spec (part : G.Partitions)
    (nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {solve} (run : AugmentedSolver G solve) : SolverSpec G true solve := by
  intro l hl
  obtain ⟨hp,ne,eu⟩ := trial_data part nonempty euler hl
  exact (run l hl).correct hp ne eu

theorem co_14_augmented (part : G.Partitions) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) (nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ [])
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {solve} (run : AugmentedSolver G solve) :
    Answers (Valid G true) (score G) (choose G solve) :=
  co_14 part deg sep (run.spec part nonempty euler)

end ConvexOrthogonal.Plane.Outer
