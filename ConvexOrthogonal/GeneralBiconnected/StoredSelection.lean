import ConvexOrthogonal.GeneralBiconnected.DominanceFlow
import ConvexOrthogonal.GeneralBiconnected.FiniteMenu

/-! §5.6. Construct an optimal rigid flow by finite selection.
This is the reference algorithm for recovery, independent of the
faster HKRS repair bounds. Only the finite list of active corners is
enumerated. The ambient type of possible corners can be infinite. -/
namespace ConvexOrthogonal.Oracle
open Common Table Recover
variable {E K D : Type} {u v : PoleSpec (Dart E)} {q : State u v}
    {A : Layout D K E} {b : Nat}

theorem scored {G : Choice D} (h : G.Indexed) {t : D → Option Letter}
    (m : G.score t = some b) :
    G.Feasible (G.encode t) ∧ G.cost (G.encode t) = (b : Int) := by
  unfold Choice.score at m
  split at m
  · rename_i valid
    obtain ⟨ok,c⟩ := Choice.complete h valid
    rw [Choice.value,Option.some.inj m] at c
    exact ⟨ok,c⟩
  contradiction

variable [DecidableEq D]

theorem finite_trial (h : A.Indexed q) {M : Messages A.child} (ok : Correct A.child M)
    {r : Requests A.child} (fit : Fits A.child r)
    (test : A.trial q M Choice.search r = some b) :
    let n := fun k => (M k (r k)).getD 0
    Priced A.child r n ∧ (A.network q r n).search = some b := by
  unfold Layout.trial at test
  split at test
  · rename_i all
    refine ⟨?_,test⟩
    intro k
    have mem := List.all_eq_true.mp all k (h.all k)
    rw [← ok.fee fit k]
    cases e : M k (r k) <;> simp [e] at mem ⊢
  contradiction

variable [DecidableEq E] [DecidableEq K]

def Stored.select (h : A.Indexed q) (M : Messages A.child) (ok : Correct A.child M)
    (min : A.candidates q = some b) : Stored A q b := by
  have he : A.scan q h.all M Choice.search = some b :=
    (Layout.scan_candidates h ok (fun r n _ =>
      Choice.search_correct (h.network r n))).trans min
  let chosen := argmin (A.assignments h.all) (A.trial q M Choice.search) he
  let r := chosen.val
  have fit : Fits A.child r := (Layout.mem_assignments h r).mp chosen.property.1
  let n := fun k => (M k (r k)).getD 0
  let G := A.network q r n
  have hit := finite_trial h ok fit chosen.property.2
  let winner := argmin (Choice.settings G.vertices.flatten) G.score hit.2
  have spec := scored (h.network r n) winner.property.2
  exact ⟨r,n,G.encode winner.val,fit,hit.1,spec.1,spec.2,min⟩

end ConvexOrthogonal.Oracle
