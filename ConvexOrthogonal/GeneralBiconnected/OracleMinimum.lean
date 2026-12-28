import ConvexOrthogonal.GeneralBiconnected.OracleSolver
import ConvexOrthogonal.GeneralBiconnected.OracleRegion

/-! §5.3, le:compatible-R-oracle. The arrangements may use different
types of dart identifiers and different sets of frozen children. All
state columns of each arrangement are enumerated by the scan. The
geometric assumptions are spelled out in Covers, separately from
correctness of the incoming tables. -/
namespace ConvexOrthogonal.Oracle
open Table Plane.Removal
variable {E J : Type} {u v : PoleSpec (Dart E)}

/-- Fix the incidence lists and port records for one skeleton order
and one placement of gadgets. The incoming messages can be Rows.read
of the stored tables. -/
structure Arrangement (q : State u v) where
  D : Type
  K : Type
  eqK : DecidableEq K
  layout : Layout D K E
  indexed : layout.Indexed q
  paid : layout.PaidRetained
  messages : Messages layout.child

variable {q : State u v} {F : Region E} {xs : List J} {B : J → Arrangement q}

structure Covers (xs : List J) (B : J → Arrangement q) (F : Region E) : Prop where
  glue : ∀ j ∈ xs, (B j).layout.Glues q F
  cut : ∀ i, F.items i → Ports q i → Small i → ∃ j ∈ xs, (B j).layout.CutOf i

def Incoming (xs : List J) (B : J → Arrangement q) :=
  ∀ j ∈ xs, Correct (B j).layout.child (B j).messages

variable [DecidableEq E]

noncomputable def Arrangement.value (X : Arrangement q) : Cost :=
  let _ : DecidableEq X.K := X.eqK
  X.layout.scan q X.indexed.all X.messages Common.Choice.solve

noncomputable def answer (xs : List J) (B : J → Arrangement q) : Cost :=
  best xs (fun j => (B j).value)

theorem Arrangement.correct (X : Arrangement q) (ok : Correct X.layout.child X.messages) :
    X.value = X.layout.witnessCost q := by
  let _ : DecidableEq X.K := X.eqK
  exact Layout.solve_correct X.indexed X.paid ok

theorem answer_below (ok : Incoming xs B) (b : Nat) :
    Below (answer xs B) b ↔
      ∃ j ∈ xs, ∃ c, (B j).layout.Attains q c ∧ c ≤ b := by
  rw [answer,best_iff]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [Arrangement.correct _ (ok j hj),Layout.witnessCost,minimum_below]

/-- Equality including infinity. The three-cap premise is also required
for the empty list of arrangements, which has no Indexed proof to read. -/
theorem le_compatible_R_oracle (h : Covers xs B F) (ok : Incoming xs B)
    (small : q.ThreeCapState) :
    answer xs B = lookup true (Item.table F.items) q := by
  apply Table.ext
  intro b
  rw [answer_below ok,lookup_below]
  constructor
  · rintro ⟨j,hj,c,att,le⟩
    obtain ⟨i,t,hi,hs,dom,_,cost⟩ := (h.glue _ hj).attains (B j).indexed att
    exact ⟨i,t,hi,hs,dom,cost ▸ le⟩
  · rintro ⟨i,t,hi,hs,rel,le⟩
    have d := rel.dominates
    have cap := State.three_cap_of_dominates d small
    obtain ⟨j,hj,cut⟩ := h.cut i hi (ports_of_state hs d) (small_of_state hs cap)
    obtain ⟨c,att,bd⟩ := cut.attains hs d
    exact ⟨j,hj,c,att,le_trans bd le⟩

theorem infinite (h : Covers xs B F) (ok : Incoming xs B) (small : q.ThreeCapState) :
    answer xs B = none ↔
      ¬ ∃ (i : Item E) (t : State u v), t.DominatesState q ∧ F.items i ∧ i.2.HasState t := by
  rw [le_compatible_R_oracle h ok small,lookup,ite_eq_left rfl,Enumeration.relax_correct]
  exact Table.unreachable

/-- A concrete optimizing choice, its integral angular flow, the common
child witnesses, and their relation to the reconstructed item. -/
def Arrangement.Witness (X : Arrangement q) (i : Item E) (b : Nat) : Prop :=
  ∃ (s : Requests X.layout.child) (n : X.K → Nat) (f : X.D → Angular)
      (z : X.K → Item E) (t : Requests X.layout.child),
    Fits X.layout.child s ∧ Priced X.layout.child s n ∧
    (X.layout.network q s n).Feasible f ∧ (X.layout.network q s n).cost f = (b : Int) ∧
    Fits X.layout.child t ∧ (∀ k, (t k).DominatesState (s k)) ∧
    Supplies X.layout.child t z ∧
    let r := (X.layout.network q s n).decode f
    X.layout.Checks q r (actual z) ∧ X.layout.Corresponds r z i ∧ X.layout.realizedCost r z = b

theorem recover (h : Covers xs B F) (ok : Incoming xs B) (small : q.ThreeCapState)
    {b : Nat} (finite : answer xs B = some b) :
    ∃ j ∈ xs, ∃ (i : Item E) (t : State u v),
      (B j).Witness i b ∧ F.items i ∧ i.2.HasState t ∧ t.DominatesState q ∧
      t.ThreeCapState ∧ Item.cost i = b ∧
      ∀ i' t', F.items i' → i'.2.HasState t' → t'.DominatesState q → b ≤ Item.cost i' := by
  have lower := finite
  rw [le_compatible_R_oracle h ok small,lookup,ite_eq_left rfl,Enumeration.relax_correct] at lower
  have lb := (Table.witness.mp lower).2
  obtain ⟨j,hj,entry⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp finite).1
  let X := B j
  let _ : DecidableEq X.K := X.eqK
  have e : X.value = some b := entry
  obtain ⟨s,n,f,mem,price,flow,cost,z,t,fit,dom,real,checks,amt,_⟩ :=
    Layout.scan_recover X.indexed (ok j hj) (Layout.minimizes X.indexed X.paid) e
  obtain ⟨i,u,hi,hu,du,cap,same,eq⟩ :=
    (h.glue _ hj).restore X.indexed checks fit.positioned real
  refine ⟨j,hj,i,u,?_,hi,hu,du,cap,eq.trans amt,fun i' t' hp hs d => lb i' t' d ⟨hp,hs⟩⟩
  exact ⟨s,n,f,z,t,(Layout.mem_assignments X.indexed _).mp mem,price,flow,cost,fit,dom,
    real,checks,same,amt⟩

end ConvexOrthogonal.Oracle
