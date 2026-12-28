import ConvexOrthogonal.GeneralBiconnected.OracleFactors

/-! §5.3, le:compatible-R-oracle at the level of incidence lists.
For a fixed arrangement of child blocks, pole sectors and gadget rows,
minimize over the possible frozen requests and all integral flows.
The semantic minimum uses actual witnesses for the frozen children and
the turns of the other gadgets. In either direction the cost comparisons
use each key exactly once. -/
namespace ConvexOrthogonal.Oracle.Layout
open Common Table
variable {D K E : Type} {u v : PoleSpec (Dart E)}

def charge (paid : List (D × D)) (r : D → Option Letter) : Nat :=
  (paid.map (fun z => if [z.1,z.2].all (fun d => (r d).isNone) then 0 else 1)).sum

theorem charge_eq (paid : List (D × D)) (r : D → Option Letter) :
    (paid.map (fun z => virtualBends [z.1,z.2] r)).sum = (charge paid r : Int) := by
  induction paid with
  | nil => rfl
  | cons z zs ih =>
    unfold charge at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Int.natCast_add]
    unfold virtualBends
    split <;> rfl

variable (A : Layout D K E) (q : State u v)

def realizedCost (r : D → Option Letter) (z : K → Item E) : Nat :=
  A.offset (fun k => Item.cost (z k)) + charge A.paid r

def Candidate (b : Nat) : Prop :=
  ∃ (s : Requests A.child) (n : K → Nat) (f : D → Angular),
    Fits A.child s ∧ Priced A.child s n ∧ (A.network q s n).Feasible f ∧
    (A.network q s n).cost f = (b : Int)

def Attains (b : Nat) : Prop :=
  ∃ (r : D → Option Letter) (z : K → Item E) (s : Requests A.child),
    Positioned A.child s ∧ Supplies A.child s z ∧ A.Checks q r (actual z) ∧
    A.realizedCost r z = b

noncomputable def candidates := minimum (A.Candidate q)
noncomputable def witnessCost := minimum (A.Attains q)

theorem bends_eq (s : Requests A.child) (n : K → Nat) (r : D → Option Letter) :
    (A.network q s n).bends r = ((A.offset n + charge A.paid r : Nat) : Int) := by
  rw [Choice.bends,charge_eq,Int.natCast_add]
  rfl

theorem offset_mono {m n : K → Nat} (h : ∀ k, m k ≤ n k) : A.offset m ≤ A.offset n := by
  apply Nat.add_le_add_left
  induction A.keys with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

variable {A q} {s : Requests A.child} {n : K → Nat} {f : D → Angular}
  {r : D → Option Letter} {z : K → Item E} {b : Nat}

theorem flow_nonneg (h : A.Indexed q) (flow : (A.network q s n).Feasible f) :
    0 ≤ (A.network q s n).cost f := by
  have le := (Choice.sound (h.network s n) flow).2
  rw [bends_eq] at le
  omega

theorem decode (h : A.Indexed q) (fit : Fits A.child s) (price : Priced A.child s n)
    (flow : (A.network q s n).Feasible f) :
    let r := (A.network q s n).decode f
    ∃ (z : K → Item E) (t : Requests A.child), Fits A.child t ∧
      (∀ k, (t k).DominatesState (s k)) ∧ Supplies A.child t z ∧
      A.Checks q r (actual z) ∧ (A.realizedCost r z : Int) ≤ (A.network q s n).cost f := by
  obtain ⟨z,t,ht,dom,real,cost,im⟩ := restore_all fit price
  obtain ⟨valid,le⟩ := Choice.sound (h.network s n) flow
  refine ⟨z,t,ht,dom,real,(network_valid.mp valid).restore h im,?_⟩
  have eq : (fun k => Item.cost (z k)) = n := funext cost
  rw [realizedCost,eq]
  rw [bends_eq] at le
  exact le

theorem encode (h : A.Indexed q) (pos : Positioned A.child s)
    (real : Supplies A.child s z) (ok : A.Checks q r (actual z)) :
    ∃ n, Priced A.child s n ∧
      (A.network q s n).Feasible ((A.network q s n).encode r) ∧
      (A.network q s n).cost ((A.network q s n).encode r) =
        ((A.offset n + charge A.paid r : Nat) : Int) ∧
      A.offset n + charge A.paid r ≤ A.realizedCost r z := by
  obtain ⟨m,hm,le,im⟩ := compress_all (ok.fits h pos real) real
  obtain ⟨flow,cost⟩ := Choice.complete (h.network s m) (network_valid.mpr (ok.restore h im))
  exact ⟨m,hm,flow,cost.trans (A.bends_eq _ _ _ _),Nat.add_le_add_right (A.offset_mono le) _⟩

theorem budget (h : A.Indexed q) (b : Nat) :
    Below (A.candidates q) b ↔ Below (A.witnessCost q) b := by
  rw [candidates,witnessCost,minimum_below,minimum_below]
  constructor
  · rintro ⟨m,⟨s,n,f,fit,price,flow,cost⟩,le⟩
    obtain ⟨z,t,ht,_,real,ok,bd⟩ := decode h fit price flow
    rw [cost] at bd
    exact ⟨_,⟨_,z,t,ht.positioned,real,ok,rfl⟩,Nat.le_trans (Int.ofNat_le.mp bd) le⟩
  · rintro ⟨_,⟨r,z,s,pos,real,ok,rfl⟩,le⟩
    obtain ⟨n,price,flow,cost,bd⟩ := encode h pos real ok
    exact ⟨_,⟨s,n,_,ok.fits h pos real,price,flow,cost⟩,Nat.le_trans bd le⟩

theorem optimum (h : A.Indexed q) : A.candidates q = A.witnessCost q :=
  Table.ext (budget h)

theorem infeasible (h : A.Indexed q) : A.candidates q = none ↔ ¬ ∃ b, A.Attains q b := by
  rw [optimum h,witnessCost,minimum_none]

/-- Every minimizing choice, including the specific integral flow kept by
the solver, restores a witness of the same cost. -/
theorem recover (h : A.Indexed q) (fit : Fits A.child s) (price : Priced A.child s n)
    (flow : (A.network q s n).Feasible f) (cost : (A.network q s n).cost f = (b : Int))
    (best : A.candidates q = some b) :
    let r := (A.network q s n).decode f
    ∃ (z : K → Item E) (t : Requests A.child), Fits A.child t ∧
      (∀ k, (t k).DominatesState (s k)) ∧ Supplies A.child t z ∧
      A.Checks q r (actual z) ∧ A.realizedCost r z = b ∧ ∀ c, A.Attains q c → b ≤ c := by
  obtain ⟨z,t,ht,dom,real,ok,bd⟩ := decode h fit price flow
  rw [optimum h,witnessCost,minimum_some] at best
  rw [cost] at bd
  exact ⟨z,t,ht,dom,real,ok,Nat.le_antisymm (Int.ofNat_le.mp bd)
    (best.2 _ ⟨_,z,t,ht.positioned,real,ok,rfl⟩),best.2⟩

end ConvexOrthogonal.Oracle.Layout
