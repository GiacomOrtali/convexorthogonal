import ConvexOrthogonal.PlaneGraphs.TrialData
import ConvexOrthogonal.PlaneGraphs.OuterSolver
import ConvexOrthogonal.PlaneGraphs.Complexity

/-!
# Scanning actual solver answers over all outer walks (`co:14`)

An assignment of finite indices and a spanning tree is the only
preparation input. It contains no flow or information about feasibility.
The answer reads the first halves of angular and artificial arcs.
-/
namespace ConvexOrthogonal.Plane.Outer
open Flow
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {E : Type} [DecidableEq E] {G H : Plane E}

structure Setup (H : Plane E) where
  I : H.subdivision.Indices
  T : I.net.Spanning H.treeRoot

theorem Ready.setup (h : Ready H) : Nonempty (Setup H) := by
  obtain ⟨I⟩ := h.part.index
  have conn := network_connected I (h.part.incidences h.degree h.orient)
    h.part h.rot h.conn h.nonempty
  obtain ⟨T⟩ := Network.spanning_exists I.net conn H.treeRoot
  exact ⟨⟨I,T⟩⟩

namespace Setup
variable (U : Setup H)

noncomputable def call := job U.I U.T

theorem valid (h : Ready H) :
    U.call.Input ∧ U.call.net.Spherical ∧ U.call.Size H.vertices.length :=
  job_spec U.I U.T h.part h.rot h.conn h.nonempty h.degree h.upper h.orient h.euler

noncomputable def output (S : External.Solver) (K : External.Rounder) : Option (AngularFlow E) :=
  let w := result U.I U.T S K
  if ∀ a, w (.inr a) = 0 then some (angles U.I (w ∘ Sum.inl)) else none

theorem correct (S : External.Solver) (K : External.Rounder) (h : Ready H)
    (hs : U.call.Exact (S.output U.call)) (hk : External.KangPayor K) :
    Answers (fun f => H.subdivision.Feasible f) H.subdivision.cost (U.output S K) := by
  let I := U.I
  let M := U.T.artificial (I.net.gamma I.cap + 1)
  let w := result I U.T S K
  let f := w ∘ Sum.inl
  let g := w ∘ Sum.inr
  have opt : I.net.AugOptimal M I.cap (Network.excess I.supply) I.supply f g :=
    Network.tree_answer U.T S K I.cap I.supply hk (U.valid h).1 hs
  have bal := h.part.supply I (h.nonempty (.O,H.outer) (by simp [faces])) h.euler
  have decision := (Network.augmented_decision I.net (U.T.connected _) bal le_rfl
    I.nonnegative_capacity I.nonnegative_cost (fun _ => le_rfl) (U.T.price _)).2 f g opt
  change Answers _ _ (if ∀ e, g e = 0 then some (angles I f) else none)
  rcases decision with ⟨unused,best⟩ | ⟨used,fail⟩
  · rw [ite_eq_left unused]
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
  · rw [ite_eq_right (by obtain ⟨e,he⟩ := used; exact fun h => he (h e))]
    apply Answers.none
    intro a ha
    obtain ⟨_,_,hf⟩ := (I.feasible_iff a).mp ha
    exact fail ⟨_,hf.real⟩

end Setup

abbrev Preparation (E : Type) [DecidableEq E] := (H : Plane E) → Option (Setup H)

def Prepared (G : Plane E) (p : Preparation E) :=
  ∀ l ∈ G.outer :: G.inner, ∃ U, p (G.trial l) = some U

theorem Source.prepared (h : Source G) : ∃ p, Prepared G p := by
  classical
  refine ⟨fun H => if r : Ready H then some (Classical.choice r.setup) else none,?_⟩
  intro l hl
  simp [h.ready hl]

variable (p : Preparation E) (S : External.Solver) (K : External.Rounder)

noncomputable def invoke : Solver E := fun H => (p H).bind fun U => U.output S K

noncomputable def duration (passes : ℕ) (H : Plane E) : ℝ :=
  match p H with
  | none => 0
  | some U => U.call.total S K (H.work U.call passes)

theorem co_14_calls (h : Source G) (hp : Prepared G p) (hk : External.KangPayor K)
    (exact : ∀ l ∈ G.outer :: G.inner, ∀ U, p (G.trial l) = some U →
      U.call.Exact (S.output U.call)) :
    Answers (Valid G true) (score G) (choose G (invoke p S K)) := by
  apply co_14 h.part h.degree h.sep
  intro l hl
  obtain ⟨U,hu⟩ := hp l hl
  simp only [invoke,hu,Option.bind_some]
  exact U.correct S K (h.ready hl) (exact l hl U hu) hk

end ConvexOrthogonal.Plane.Outer
