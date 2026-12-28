import ConvexOrthogonal.PlaneGraphs.AllTrialsQuery

/-! §3.4 co:14. A comparison uses the two constant-size price fields.
The retained answer is a pair of references to the original face and
the restored output. The scan does not recalculate a score from a shape.
-/
namespace ConvexOrthogonal.Plane.Outer.Batch
open Report
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {E : Type} {G : Plane E}

/-- Count only comparisons of two finite scores. -/
def compete (x y : Option (Ticket E)) : ℕ × Option (Ticket E) :=
  (if x.isSome && y.isSome then 1 else 0, better price x y)

def sweep (f : Face G → Option (Ticket E)) : List (Face G) → ℕ × Option (Ticket E)
  | [] => (0,none)
  | l :: ls =>
    let w := sweep f ls
    let a := compete (f l) w.2
    (a.1 + w.1,a.2)

theorem sweep_eq (f : Face G → Option (Ticket E)) (ls : List (Face G)) :
    (sweep f ls).2 = scan price f ls ∧ (sweep f ls).1 ≤ ls.length := by
  induction ls with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons l ls ih =>
    simp only [sweep,compete,ih.1,scan,List.length_cons,true_and]
    split <;> omega

variable [DecidableEq E]

def Won (G : Plane E) (x : Option (Ticket E)) :=
  (x = none ∧ ¬∃ y, Valid G true y) ∨
    ∃ (l : List (Dart E)) (s : Shape E),
      x = some (l,describe G s) ∧ Valid G true (l,s) ∧
        ∀ y, Valid G true y → G.cost s ≤ G.cost y.2

theorem won {f : Face G → Option (Ticket E)}
    (ok : ∀ l, Answers (fun x => x.1 = l.1 ∧ admissible G x) price (f l)) :
    Won G (sweep f (visits G)).2 := by
  rw [(sweep_eq _ _).1]
  have ans := scan_correct (bs := visits G) fun l _ => ok l
  have candidate (y : Candidate E) (hy : Valid G true y) :
      ∃ l ∈ visits G, y.1 = l.1 ∧ admissible G (y.1,describe G y.2) :=
    ⟨⟨y.1,hy.1⟩,List.mem_attach _ _,rfl,y.2,hy.2,rfl⟩
  generalize scan price f (visits G) = z at ans ⊢
  cases ans with
  | none no =>
    refine .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    exact no (y.1,describe G y.2) (candidate y hy)
  | some x hx least =>
    obtain ⟨l,_,eq,s,hs,w⟩ := hx
    refine .inr ⟨x.1,s,congrArg some (Prod.ext rfl w),
      ⟨eq.symm ▸ l.2,hs⟩,?_⟩
    intro y hy
    have le := least (y.1,describe G y.2) (candidate y hy)
    unfold price at le
    rw [w] at le
    exact Int.ofNat_le.mp le

variable (h : Source G) (a : G.Numbers) (S : External.Solver) (K : External.Rounder)

noncomputable def solve :=
  sweep (fun l => (test h a S K l).2) (visits G)

/-- The twelve constant operations in localWork cover two visits of
the face list, the status tests, two header reads, at most one comparison
and retention of the winner by reference. -/
structure Certified : Prop where
  files : ∀ l : Face G, Generated (domain h l) a true
  work : ∀ l : Face G,
    (build G l.1).1 + (test h a S K l).1 + 2*G.edges.length + 12 ≤ localWork l
  linear : ∀ l : Face G, localWork l ≤ 230*G.vertices.length
  comparisons : (solve h a S K).1 ≤ (G.outer :: G.inner).length
  optimum : Won G (solve h a S K).2

theorem certify (opt : ∀ l : Face G, (call h a l).Optimal (build G l.1).2 true S K) :
    Certified h a S K := by
  refine ⟨fun l => generated _ _ _,fun l => (one h a S K l (opt l)).2,
    fun l => local_bound l h,?_,won (fun l => (one h a S K l (opt l)).1)⟩
  exact (sweep_eq _ (visits G)).2.trans (List.length_attach.le)

noncomputable def fixed (l : Face G) :=
  (call h a l).elapsed (overhead (domain h l) a) S K

noncomputable def elapsed :=
  ((visits G).map fun l => fixed h a S K l + localWork l).sum

end ConvexOrthogonal.Plane.Outer.Batch
