import ConvexOrthogonal.PlaneGraphs.OuterTrials

/-!
# §3.4, co:14. Selecting an optimal outer face

The scan makes one call per facial walk and keeps a witness (walk and
shape). An infeasible trial cannot mask a feasible one. Its argument is
a solver for the fixed-embedding networks of th:1.
-/
namespace ConvexOrthogonal.Plane.Outer
variable {A B : Type}

/-- Specification of a minimum-cost search that can also report failure. -/
inductive Answers (P : A → Prop) (cost : A → Int) : Option A → Prop
  | none (absent : ∀ a, ¬ P a) : Answers P cost none
  | some (a) (valid : P a) (least : ∀ x, P x → cost a ≤ cost x) : Answers P cost (some a)

def better (cost : A → Int) : Option A → Option A → Option A
  | none, y => y
  | x, none => x
  | some a, some b => if cost a ≤ cost b then some a else some b

theorem Answers.union {P Q : A → Prop} {cost : A → Int} {x y}
    (hx : Answers P cost x) (hy : Answers Q cost y) :
    Answers (fun a => P a ∨ Q a) cost (better cost x y) := by
  cases hx with
  | none hp =>
    cases hy with
    | none hq => exact .none fun a h => h.elim (hp a) (hq a)
    | some b hb lb => exact .some b (.inr hb) fun a h => lb a (h.resolve_left (hp a))
  | some a ha la =>
    cases hy with
    | none hq => exact .some a (.inl ha) fun b h => la b (h.resolve_right (hq b))
    | some b hb lb =>
      simp only [better]
      split
      · next h =>
        exact .some a (.inl ha) fun z hz => hz.elim (la z) (fun p => Int.le_trans h (lb z p))
      · next h =>
        have le : cost b ≤ cost a := by omega
        exact .some b (.inr hb) fun z hz => hz.elim (fun p => Int.le_trans le (la z p)) (lb z)

/-- Exactly one score comparison when both candidates are feasible. -/
def scan (cost : A → Int) (query : B → Option A) : List B → Option A
  | [] => none
  | b :: bs => better cost (query b) (scan cost query bs)

theorem scan_correct {cost : A → Int} {query : B → Option A} {P : B → A → Prop}
    {bs : List B} (h : ∀ b ∈ bs, Answers (P b) cost (query b)) :
    Answers (fun a => ∃ b ∈ bs, P b a) cost (scan cost query bs) := by
  induction bs with
  | nil => exact .none fun _ => by simp
  | cons b bs ih =>
    have hu := (h b (by simp)).union (ih fun c hc => h c (by simp [hc]))
    simpa [scan, or_and_right, exists_or] using hu

variable {E : Type} [DecidableEq E] {G : Plane E} {test : Bool}

abbrev Candidate (E : Type) := List (Dart E) × Shape E
abbrev AngularFlow (E : Type) := SubDart E → Angular
abbrev Solver (E : Type) := Plane E → Option (AngularFlow E)

def score (G : Plane E) (x : Candidate E) : Int := G.cost x.2

def Valid (G : Plane E) (test : Bool) (x : Candidate E) : Prop :=
  x.1 ∈ G.outer :: G.inner ∧ (G.atFace x.1).Convex x.2 test

def SolverSpec (G : Plane E) (test : Bool) (solve : Solver E) : Prop :=
  ∀ l ∈ G.outer :: G.inner, let H := G.trial l
    Answers (fun f => H.subdivision.Feasible f test) H.subdivision.cost (solve H)

def query (G : Plane E) (solve : Solver E) (l : List (Dart E)) : Option (Candidate E) :=
  (solve (G.trial l)).map fun f => (l, ((G.trial l).decode f).switch (flipAt l))

def choose (G : Plane E) (solve : Solver E) : Option (Candidate E) :=
  scan (score G) (query G solve) (G.outer :: G.inner)

variable (h : G.Partitions) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) {solve : Solver E}

include h deg sep in
theorem query_correct (hs : SolverSpec G test solve) {l} (hl : l ∈ G.outer :: G.inner) :
    Answers (fun x => x.1 = l ∧ (G.atFace l).Convex x.2 test) (score G) (query G solve l) := by
  have hi := trial_incidences h deg sep hl
  have ans := hs l hl
  unfold query
  dsimp only at ans
  generalize solve (G.trial l) = z at ans ⊢
  cases ans with
  | none absent =>
    apply Answers.none
    rintro ⟨_,s⟩ ⟨_,valid⟩
    obtain ⟨f,hf,_⟩ := (trial_budget h deg sep hl test (G.cost s)).mpr
      ⟨s,valid,Int.le_refl _⟩
    exact absent f hf
  | some f hf least =>
    obtain ⟨ok,_,best⟩ := th_1_optimal_for hi hf least
    apply Answers.some
    · refine ⟨rfl, ?_⟩
      dsimp only
      rw [← switch_convex _ (flipAt l), Shape.switch_twice]
      exact ok
    · rintro ⟨_,s⟩ ⟨_,valid⟩
      have le := best (s.switch (flipAt l)) ((switch_convex _ _ _ _).mpr valid)
      change ((G.atFace l).cost (((G.trial l).decode f).switch (flipAt l)) : Int) ≤
        ((G.atFace l).cost s : Int)
      rw [← switch_cost _ (flipAt l), Shape.switch_twice, ← switch_cost _ (flipAt l) s]
      exact Int.ofNat_le.mpr le

include h deg sep in
/-- Fixed rotation system, with either §3 or §6 outer-face test. -/
theorem co_14 (hs : SolverSpec G test solve) :
    Answers (Valid G test) (score G) (choose G solve) := by
  have hr := scan_correct (fun l hl => query_correct h deg sep hs (l := l) hl)
  have he : (fun x : Candidate E => ∃ l ∈ G.outer :: G.inner,
      x.1 = l ∧ (G.atFace l).Convex x.2 test) = Valid G test := by
    funext x
    apply propext
    exact ⟨fun ⟨_,hl,he,hv⟩ => ⟨he.symm ▸ hl, he.symm ▸ hv⟩,
      fun ⟨hl,hv⟩ => ⟨_,hl,rfl,hv⟩⟩
  rw [he] at hr
  exact hr

include h deg sep in
theorem co_14_none (hs : SolverSpec G test solve) :
    choose G solve = none ↔ ¬ ∃ x, Valid G test x := by
  have hr := co_14 h deg sep hs
  generalize choose G solve = z at hr ⊢
  cases hr with
  | none absent => exact iff_of_true rfl fun ⟨x,hx⟩ => absent x hx
  | some x hx _ => exact iff_of_false (by simp) fun p => p ⟨x,hx⟩

include h deg sep in
theorem co_14_some (hs : SolverSpec G test solve) {x} (hx : choose G solve = some x) :
    Valid G test x ∧ ∀ y, Valid G test y → G.cost x.2 ≤ G.cost y.2 := by
  have hr := co_14 h deg sep hs
  rw [hx] at hr
  cases hr with
  | some _ valid least => exact ⟨valid,fun y hy => Int.ofNat_le.mp (least y hy)⟩

/-- This supplies existence for the solver specification independently of
any time bound. No claim is made that classical choice computes a flow. -/
theorem solver_exists (E : Type) [DecidableEq E] (test : Bool) :
    ∃ solve : Solver E, ∀ G : Plane E, G.Partitions → (∀ v ∈ G.vertices, 2 ≤ v.length) →
      G.SeparateSides → SolverSpec G test solve := by
  classical
  have one (H : Plane E) : ∃ a : Option (AngularFlow E), H.Incidences →
      Answers (fun f => H.subdivision.Feasible f test) H.subdivision.cost a := by
    by_cases ok : H.Incidences
    · by_cases possible : ∃ s, H.Convex s test
      · obtain ⟨f,hf,least⟩ := optimal_flow_exists ok possible
        exact ⟨some f,fun _ => .some f hf least⟩
      · refine ⟨none, fun _ => .none fun f hf => ?_⟩
        exact possible ((th_1_feasible_for ok test).mp ⟨f,hf⟩)
    · exact ⟨none,fun hi => False.elim (ok hi)⟩
  exact ⟨fun H => Classical.choose (one H),
    fun _ hp hd hs _ hl => Classical.choose_spec (one _) (trial_incidences hp hd hs hl)⟩

end ConvexOrthogonal.Plane.Outer
