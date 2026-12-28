import ConvexOrthogonal.PlaneGraphs.SolverFiles

/-! §§3.4 and 6. Materialized node and arc records, and the
circulation entries passed from the solver to the rounder. -/
namespace ConvexOrthogonal.Flow.Network
open External
variable {V A X Y : Type}

structure Table (f : X → Y) (xs : List (X × Y)) : Prop where
  unique : (xs.map Prod.fst).Nodup
  entries : ∀ x y, (x,y) ∈ xs ↔ y = f x

def Listing.tab (l : Listing X) (f : X → Y) := l.xs.map fun i => (i,f i)

theorem Listing.table (l : Listing X) (f : X → Y) : Table f (l.tab f) := by
  constructor
  · simpa [tab,Function.comp_def] using l.nd
  intro x y
  simp [tab,l.all,eq_comm]

structure Tape (V A : Type) where
  supply : List (V × ℤ)
  lines : List (A × Line V)

def File.pack (F : File V A) : Tape V A :=
  ⟨F.vertices.tab F.supply,F.arcs.tab F.info⟩

def File.send (F : File V A) (f : A → ℝ) :=
  F.circle.arcs.tab (Sum.elim f (lift (load F.supply)))

structure Tape.Presents (t : Tape V A) (N : Network V A) (u : A → ℤ) (b : V → ℤ) : Prop where
  supply : Table b t.supply
  unique : (t.lines.map Prod.fst).Nodup
  lines : ∀ a d, (a,d) ∈ t.lines ↔ d.src = N.src a ∧ d.dst = N.dst a ∧
    d.cap = u a ∧ (d.cost : ℝ) = N.cost a

theorem File.Valid.pack {F : File V A} {N : Network V A} {u : A → ℤ} {b : V → ℤ}
    (h : F.Valid N u b) : F.pack.Presents N u b := by
  have t := F.arcs.table F.info
  refine ⟨h.balance ▸ F.vertices.table F.supply,t.unique,?_⟩
  intro a d
  change (a,d) ∈ F.arcs.tab F.info ↔ _
  rw [t.entries,← h.src,← h.dst,← h.cap,← h.cost,Int.cast_inj]
  cases d
  cases F.info a
  simp

structure Delivered (P : Request) (before : Tape P.V P.A)
    (after : Tape P.closed.V P.closed.A)
    (transfer : (P.A → ℝ) → List (P.closed.A × ℝ)) : Prop where
  solver : before.Presents P.net P.cap P.supply
  rounder : after.Presents P.closed.net P.closed.cap P.closed.supply
  solution : ∀ r, Table (P.extend r) (transfer r)

theorem delivered [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {F : File V A} {N : Network V A} {u : A → ℤ} {b : V → ℤ} (h : F.Valid N u b) :
    Delivered (N.request u b) F.split.pack F.split.circle.pack F.split.send := by
  refine ⟨h.split.pack,h.split.circle.pack,?_⟩
  intro r
  let g : (A ⊕ A) → ℝ := r
  have e := h.split.balance
  change Table (Sum.elim g (lift (load (zeroExtend A b)))) _
  rw [← e]
  exact F.split.circle.arcs.table _

namespace File

/-- Number of visited input and output records in a tabulation.
Rows are constant-size records built from indexed fields. -/
def visits (F : File V A) :=
  F.pack.supply.length + F.pack.lines.length +
  F.circle.pack.supply.length + F.circle.pack.lines.length + F.circle.arcs.xs.length

theorem transfer_length (F : File V A) (r : A → ℝ) :
    (F.send r).length = F.circle.arcs.xs.length := List.length_map _

theorem visits_eq [Fintype V] [Fintype A] (F : File V A) :
    F.visits = 4*Fintype.card V + 3*Fintype.card A + 1 := by
  simp only [visits,pack,Listing.tab,List.length_map,Listing.length,Fintype.card_sum,
    Fintype.card_unit]
  omega

end File
end ConvexOrthogonal.Flow.Network
