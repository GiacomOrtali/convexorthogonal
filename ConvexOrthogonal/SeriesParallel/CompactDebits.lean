import ConvexOrthogonal.SeriesParallel.CompactTuples
import ConvexOrthogonal.SeriesParallel.CompactWords
import ConvexOrthogonal.SeriesParallel.CompactOptimize

/-!
§4.5 th:28. A charge per record for backtracking to compact output.
The rows used in the analysis are extensionally the exact cache:
cache_eq below also proves equality as ordered lists, so lookup
probe counts are unchanged. No semantic minimization is executed
when constructing the compact output.

The charge allows all permutations to be tested, even on an early
tie. In addition to the scan charges it allows up to three child
addresses, six order comparisons, a gate visit and a record write.
-/
namespace ConvexOrthogonal
open SPQR SPQR.Meter Recover.Compact Table
variable {E : Type} {u v : PoleSpec (Dart E)} {P : Region E}
    {s : State u v} {n : Nat} [DecidableEq E]

namespace Recover.Compact.Choice

noncomputable def cached (_t : Choice E P s n) : Rows u v :=
  Rows.write false (Item.table (Region.items P))

theorem cached_size (t : Choice E P s n) : t.cached.length ≤ StateCode.bound :=
  Rows.size _ _

theorem cached_plan {p : Plan E u v} (h : p.edges.Nodup) (t : Choice E p.region s n) :
    t.cached = p.evaluate false := by
  change Rows.write false p.optimum = _
  rw [← p.exact h]
  cases p <;> simp only [Plan.evaluate,Plan.finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows]

def rate := events.length + generateLimit + 20
def gateFee :=
  rate*(255*(1+1)) + rate*twoLimit + rate*bothLimit + rate*threeLimit + rate*sixLimit + 41

noncomputable def debit {u v : PoleSpec (Dart E)} {P : Region E}
    {s : State u v} {n : Nat} (t : Choice E P s n) : Nat :=
  match t with
  | .edge .. =>
    (wordScan (fun w => Chain.Accepts 4 s w ∧ w.length = n)).addressed + 2
  | .series _ _ _ a b _ _ =>
    debit a + debit b + ((twoChoices a.cached b.cached (sTest s) n).addressed + 24)
  | .parallel _ _ _ _ a b _ _ =>
    debit a + debit b + ((Meter.both a.cached b.cached s).addressed +
      (twoChoices a.cached b.cached (pTest s) n).addressed + 26)
  | .triple _ _ _ _ _ a b c _ _ =>
    debit a + debit b + debit c + ((Meter.six a.cached b.cached c.cached s).addressed +
      (threeChoices a.cached b.cached c.cached s n).addressed + 41)

set_option maxHeartbeats 650000 in
theorem debit_le (t : Choice E P s n) : t.debit ≤ gateFee * t.visits := by
  induction t with
  | edge =>
    rw [debit,visits,Nat.mul_one]
    apply Nat.le_trans (Nat.add_le_add (wordScan_bound _).addressed (Nat.le_refl _))
    unfold gateFee rate
    omega
  | series _ _ _ a b _ _ ha hb =>
    rw [debit,visits,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    apply Nat.add_le_add (Nat.add_le_add ha hb)
    apply Nat.le_trans (Nat.add_le_add
      (twoChoices_bound a.cached_size b.cached_size (fun _ _ => tests_bound _)).addressed
      (Nat.le_refl _))
    unfold gateFee rate
    omega
  | parallel _ _ _ _ a b _ _ ha hb =>
    rw [debit,visits,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    apply Nat.add_le_add (Nat.add_le_add ha hb)
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add
      (both_bound a.cached_size b.cached_size _).addressed
      (twoChoices_bound a.cached_size b.cached_size (fun _ _ => tests_bound _)).addressed)
      (Nat.le_refl _))
    unfold gateFee rate
    omega
  | triple _ _ _ _ _ a b c _ _ ha hb hc =>
    rw [debit,visits,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc)
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add
      (six_bound a.cached_size b.cached_size c.cached_size _).addressed
      (threeChoices_bound a.cached_size b.cached_size c.cached_size _).addressed)
      (Nat.le_refl _))
    unfold gateFee rate
    omega

end Recover.Compact.Choice

namespace SPQR.Instructions
open Direction
variable {N V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)]

theorem cache_eq (I : Instructions D L) (ns : List N) (all : ∀ i, i ∈ ns)
    (b : Slots D.tree) (ds : List (Direction D.tree))
    (ok : ds.Pairwise Ready) (nd : ds.Nodup) (full : ∀ d, d ∈ ds)
    (i : Wire D) {q : State (L i).1 (L i).2}
    (t : Choice E (I.expand ns all i).region q n) :
    t.cached = read b (I.fill b false ds) i := by
  rw [get_fill,I.computed ns all false ok nd full]
  exact t.cached_plan (I.owns ns all i).1

end SPQR.Instructions
end ConvexOrthogonal
