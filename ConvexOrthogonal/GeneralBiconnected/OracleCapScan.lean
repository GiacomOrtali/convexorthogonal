import ConvexOrthogonal.GeneralBiconnected.OracleMessage

/-! §5.3, sec:oracle-children, le:compatible-R-oracle. Restrict
the frozen requests at the selected non-chain children to mixed
states prescribing at least one cap on the O side. This filter is
applied before the child fee lookups and before the flow trial.
A dominating realization can lose a cap, so the filter is applied
only to the request. -/

namespace ConvexOrthogonal.Oracle
open Table Plane.Removal
variable {E D K : Type} {u v : PoleSpec (Dart E)} {q t : State u v}
  {F : Region E} {i : Item E} {A : Layout D K E} {b : Nat}

def hasCap (s : State u v) : Bool :=
  (decide (s.kind.left = .O) && decide (0 < (Counts.recover .O s.L).ff)) ||
  (decide (s.kind.right = .O) && decide (0 < (Counts.recover .O s.R).ff))

theorem hasCap_iff : hasCap t = true ↔
    ∃ b, kind t.kind b = .O ∧ 0 < (Counts.recover .O (label t b)).ff := by
  simp only [hasCap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩
  · rintro ⟨_|_,h⟩
    · exact .inl h
    · exact .inr h

theorem hasCap_real (h : i.2.HasState t) :
    hasCap t = true ↔ ∃ b, kind i.2.kind b = .O ∧ 0 < caps (side i b) := by
  rw [hasCap_iff,← h.1]
  apply exists_congr
  intro b
  apply and_congr_right
  intro e
  have ok : Admissible .O (side i b) := by
    rw [← e]
    cases b
    · exact i.2.left_ok
    · exact i.2.right_ok
  have eq : label t b = summary (side i b) := by
    cases b
    · exact h.2.1.symm
    · exact h.2.2.1.symm
  rw [eq,Counts.recover_summary _ _ ok]
  rfl

namespace Layout
variable {mark : K → Bool} {s : Requests A.child}

def marked (A : Layout D K E) (mark : K → Bool) (s : Requests A.child) : Bool :=
  A.keys.all (fun k => !mark k || hasCap (s k))

theorem marked_iff (idx : A.Indexed q) :
    A.marked mark s = true ↔ ∀ k, mark k = true → hasCap (s k) = true := by
  simp only [marked,List.all_eq_true,idx.all,forall_true_left]
  apply forall_congr'
  intro k
  cases mark k <;> simp

def CapCutOf (A : Layout D K E) (mark : K → Bool) (i : Item E) :=
  ∃ r z s, A.Records r z s ∧ A.marked mark s = true ∧ A.Corresponds r z i ∧
    A.realizedCost r z ≤ Item.cost i

variable [DecidableEq E] [DecidableEq K]

def capScan (A : Layout D K E) (q : State u v) (all : ∀ k, k ∈ A.keys)
    (M : Messages A.child) (solve : Common.Choice D → Cost) (mark : K → Bool) : Cost :=
  best ((A.assignments all).filter (A.marked mark)) (A.trial q M solve)

theorem capScan_le (idx : A.Indexed q) {M : Messages A.child} {solve : Common.Choice D → Cost}
    (h : Below (A.capScan q idx.all M solve mark) b) :
    Below (A.scan q idx.all M solve) b := by
  obtain ⟨s,m,t⟩ := best_iff.mp h
  exact best_iff.mpr ⟨s,(List.mem_filter.mp m).1,t⟩

theorem CapCutOf.below (cut : A.CapCutOf mark i) (idx : A.Indexed q) {M : Messages A.child}
    {solve : Common.Choice D → Cost} (ok : Correct A.child M) (sol : A.Minimizes q solve)
    (hs : i.2.HasState t) (hd : t.DominatesState q) (le : Item.cost i ≤ b) :
    Below (A.capScan q idx.all M solve mark) b := by
  obtain ⟨r,z,s,recs,marked,same,cost⟩ := cut
  have checks := recs.checks same hs hd
  have fit := checks.fits idx recs.1 recs.2.1
  obtain ⟨n,price,flow,eq,bd⟩ := encode idx recs.1 recs.2.1 checks
  refine best_iff.mpr ⟨s,List.mem_filter.mpr ⟨(mem_assignments idx s).mpr fit,marked⟩,
    (trial_iff idx ok sol fit).mpr ⟨n,_,price,flow,?_⟩⟩
  rw [eq]
  exact Int.ofNat_le.mpr (le_trans bd (le_trans cost le))

end Layout

namespace Menu
variable [DecidableEq E]

abbrev Masks (m : Menu q) := ∀ j, (m.atChoice j).K → Bool

noncomputable def capValue (m : Menu q) (mark : m.Masks) : Cost :=
  best m.choices fun j =>
    let X := m.atChoice j
    let _ := X.eqK
    X.layout.capScan q X.indexed.all X.messages Common.Choice.solve (mark j)

def CapCuts (m : Menu q) (mark : m.Masks) (F : Region E) :=
  ∀ i, F.items i → Ports q i → Small i →
    ∃ j ∈ m.choices, (m.atChoice j).layout.CapCutOf (mark j) i

variable {m : Menu q} {mark : m.Masks}

theorem capValue_correct (cover : m.Covers F) (ok : m.Incoming)
    (cuts : m.CapCuts mark F) (small : q.ThreeCapState) :
    m.capValue mark = lookup true (Item.table F.items) q := by
  apply Table.ext
  intro b
  constructor
  · intro test
    rw [← le_compatible_R_oracle cover ok small]
    obtain ⟨j,hj,bound⟩ := best_iff.mp test
    let _ := (m.atChoice j).eqK
    exact best_iff.mpr ⟨j,hj,Layout.capScan_le (m.atChoice j).indexed bound⟩
  · intro target
    obtain ⟨i,t,hi,hs,rel,le⟩ := lookup_below.mp target
    have d := rel.dominates
    obtain ⟨j,hj,cut⟩ := cuts i hi (ports_of_state hs d)
      (small_of_state hs (State.three_cap_of_dominates d small))
    let _ := (m.atChoice j).eqK
    exact best_iff.mpr ⟨j,hj,cut.below (m.atChoice j).indexed (ok j hj)
      (Layout.minimizes (m.atChoice j).indexed (m.atChoice j).paid) hs d le⟩

end Menu
end ConvexOrthogonal.Oracle
