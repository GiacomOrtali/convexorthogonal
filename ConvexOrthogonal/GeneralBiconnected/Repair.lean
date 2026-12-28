module

public import ConvexOrthogonal.GeneralBiconnected.RepairRun
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Local flow repair without a shortest-path assumption

A finiteness argument suffices for existence of the shortest walks used
in `repair`. It does **not** implement the linear-time planar algorithm.
-/

@[expose] public section
namespace ConvexOrthogonal.Flow.Network

variable {V A : Type*} {N : Network V A} {u f : A → ℤ}
variable {π : V → ℝ} {s t : V} {m : Move A} {p : List (Move A)}

theorem walk_of_reaches (h : N.Reaches u f s t) : ∃ p, N.Walk u f s t p := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail _ step ih =>
    obtain ⟨p, w⟩ := ih
    rcases step with ⟨e, ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩⟩
    · exact ⟨_, w.snoc (m := (e,false)) (sub_pos.mpr hr)⟩
    · exact ⟨_, w.snoc (m := (e,true)) hr⟩

/-- If an original arc occurs, either one of its endpoints is the
start of a suffix. This also handles opposite residual directions. -/
private theorem suffix_at_arc (hp : N.Potential u f π) (w : N.Walk u f s t p)
    (simple : (p.map Prod.fst).Nodup) (h : m.1 ∈ p.map Prod.fst) :
    ∃ q, N.Walk u f (N.tail m) t q ∧ (q.map Prod.fst).Nodup ∧
      N.distance π q ≤ N.distance π p := by
  induction w with
  | nil => contradiction
  | @cons t a p hr wt ih =>
    have hs := (List.nodup_cons.mp simple).2
    have le : N.distance π p ≤ N.distance π (a :: p) :=
      le_add_of_nonneg_left (length_nonneg hp hr)
    rcases List.mem_cons.mp h with he | hm
    · have htail : N.tail m = N.tail a ∨ N.tail m = N.head a := by
        unfold tail head
        rw [he]
        split <;> split <;> simp
      rcases htail with h1 | h2
      · rw [h1]
        exact ⟨_, .cons hr wt, simple, le_rfl⟩
      · rw [h2]
        exact ⟨_, wt, hs, le⟩
    · obtain ⟨q, wq, sq, eq⟩ := ih hs hm
      exact ⟨_, wq, sq, le_trans eq le⟩

theorem Walk.simplify (w : N.Walk u f s t p) (hp : N.Potential u f π) :
    ∃ q, N.Walk u f s t q ∧ (q.map Prod.fst).Nodup ∧ N.distance π q ≤ N.distance π p := by
  induction w with
  | nil => exact ⟨[], .nil _, by simp, le_rfl⟩
  | @cons t m p hr _ ih =>
    obtain ⟨q, wq, sq, le⟩ := ih
    by_cases h : m.1 ∈ q.map Prod.fst
    · obtain ⟨r, wr, sr, le'⟩ := suffix_at_arc hp wq sq h
      exact ⟨_, wr, sr, le_trans le' (le_trans le (le_add_of_nonneg_left (length_nonneg hp hr)))⟩
    · exact ⟨_, .cons hr wq, List.nodup_cons.mpr ⟨h, sq⟩, add_le_add_right le _⟩

variable [Fintype A]

theorem exists_shortest (hp : N.Potential u f π) (h : N.Reaches u f s t) :
    ∃ p, N.Walk u f s t p ∧ (p.map Prod.fst).Nodup ∧
      ∀ q, N.Walk u f s t q → N.distance π p ≤ N.distance π q := by
  classical
  let P := {p : List (Move A) // p.Nodup}
  let S : Finset P := Finset.univ.filter (fun p =>
    N.Walk u f s t p.val ∧ (p.val.map Prod.fst).Nodup)
  have mem (p : P) : p ∈ S ↔ N.Walk u f s t p.val ∧ (p.val.map Prod.fst).Nodup := by simp [S]
  obtain ⟨_, w⟩ := walk_of_reaches h
  obtain ⟨q, wq, sq, _⟩ := w.simplify hp
  have hn : S.Nonempty := ⟨⟨q, sq.of_map _⟩, (mem _).mpr ⟨wq, sq⟩⟩
  obtain ⟨p, hmem, best⟩ := Finset.exists_max_image S (fun p => -N.distance π p.val) hn
  obtain ⟨wp, sp⟩ := (mem p).mp hmem
  refine ⟨_, wp, sp, ?_⟩
  intro r wr
  obtain ⟨l, wl, sl, le⟩ := wr.simplify hp
  have hl := best ⟨l, sl.of_map _⟩ ((mem _).mpr ⟨wl, sl⟩)
  exact le_trans (neg_le_neg_iff.mp hl) le

/-- The solver specification follows for every finite directed multigraph
with nonnegative residual lengths. -/
theorem shortest_paths (N : Network V A) (u : A → ℤ) : N.ShortestPaths u := by
  classical
  intro f π s _ hp
  have choose_path (t : V) :
      ∃ p, N.Reaches u f s t → N.Walk u f s t p ∧ (p.map Prod.fst).Nodup ∧
        ∀ q, N.Walk u f s t q → N.distance π p ≤ N.distance π q := by
    by_cases h : N.Reaches u f s t
    · obtain ⟨p, ok⟩ := exists_shortest hp h
      exact ⟨p, fun _ => ok⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose p spec using choose_path
  refine ⟨fun t => N.distance π (p t), ?_, ?_⟩
  · intro t h
    exact ⟨⟨_, (spec t h).1, rfl⟩, (spec t h).2.2⟩
  · intro t h
    exact ⟨_, (spec t h).1, rfl, (spec t h).2.1⟩

/-- §5.4 `le:local-flow-repair`. Termination, optimality and number of
augmentations. No planarity hypothesis is needed for these conclusions. -/
theorem local_flow_repair [Fintype V] [DecidableEq V] [DecidableEq A]
    {v : A → ℤ} {b c : V → ℤ} (hf : N.Feasible u b f) (hp : N.Potential u f π)
    (feas : ∃ r, N.RealFeasible v c r) :
    ∃ r η n, N.Run v c (N.adjust v f π) π r η n ∧
      N.Optimal v c r ∧ N.Potential v r η ∧ (n : ℤ) ≤ delta u v b c :=
  repair hf hp feas (N.shortest_paths v)

end ConvexOrthogonal.Flow.Network
