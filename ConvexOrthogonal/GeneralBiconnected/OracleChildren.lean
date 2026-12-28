import ConvexOrthogonal.GeneralBiconnected.OracleRows

/-! §5.3, le:compatible-R-oracle. Fix a skeleton embedding, a set
of frozen children, and the agreed orders and sectors at their poles.
Only the summaries vary. The tables here range over all permitted
embeddings of each child. Both restored sides use a single minimizer. -/
namespace ConvexOrthogonal.Oracle
open Join Compatibility
variable {E K : Type}

structure Child (E : Type) where
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  portU : PortRecord u
  portV : PortRecord v
  role : PairType
  family : Item E → Prop

namespace Child
variable {c : Child E}

abbrev Request (c : Child E) := State c.u c.v

def Fits (c : Child E) (s : c.Request) :=
  s.portU = c.portU ∧ s.portV = c.portV ∧ s.kind = c.role ∧ s.ThreeCapState

noncomputable def fee (c : Child E) : c.Request → Table.Cost :=
  State.dominanceTable (Item.table c.family)

def fixed (c : Child E) (s : c.Request) (b : Bank) : Word :=
  (Frozen.pick (kind s.kind b) (label s b)).getD []

variable {s t : c.Request} {i : Item E} {n : Nat}

theorem Fits.shortest (h : c.Fits s) (b : Bank) :
    Frozen.Shortest (kind c.role b) (label s b) (c.fixed s b) := by
  obtain ⟨_,_,role,cap⟩ := h
  obtain ⟨a,z,ha,hz,sa,sz⟩ := Frozen.frozen_words s cap
  rw [← role]
  cases b
  · simpa only [fixed,kind,label,ha,Option.getD_some] using sa
  · simpa only [fixed,kind,label,hz,Option.getD_some] using sz

theorem Fits.dominates (h : c.Fits s) (d : t.DominatesState s) : c.Fits t :=
  ⟨d.1.trans h.1,d.2.1.trans h.2.1,d.2.2.1.trans h.2.2.1,
    State.three_cap_of_dominates d h.2.2.2⟩

theorem Fits.real_words (h : c.Fits s) (hi : Item.realizes c.family i s) (b : Bank) :
    Admissible (kind c.role b) (side i b) ∧ summary (side i b) = label s b := by
  have role := hi.2.1.trans h.2.2.1
  cases b
  · exact ⟨by rw [← role]; exact i.2.left_ok,hi.2.2.1⟩
  · exact ⟨by rw [← role]; exact i.2.right_ok,hi.2.2.2.1⟩

/-- Reading the exact state from a child permits compression to the two
reserved words, even if the child is more expensive than its table entry. -/
theorem compress (hs : c.Fits s) (hi : Item.realizes c.family i s) :
    Table.Below (c.fee s) (Item.cost i) ∧
    ∀ b, Improves (kind c.role b) (c.fixed s b) (side i b) := by
  refine ⟨Table.dominance_below.mpr ⟨s,s.dominates_refl,Table.exact_below.mpr
    ⟨i,hi,Nat.le_refl _⟩⟩,fun b => ?_⟩
  have hw := hs.shortest b
  obtain ⟨ok,eq⟩ := hs.real_words hi b
  exact ⟨hw.1,ok,by rw [hw.2.1,eq]; exact Dominates.refl ..⟩

/-- The state of the minimizer can improve on the request. The ports,
the type and the bound of three caps remain unchanged or valid. -/
theorem restore (hs : c.Fits s) (price : c.fee s = some n) :
    ∃ (i : Item E) (t : c.Request),
      c.Fits t ∧ t.DominatesState s ∧ Item.realizes c.family i t ∧
      Item.cost i = n ∧ ∀ b, Improves (kind c.role b) (side i b) (c.fixed s b) := by
  obtain ⟨⟨i,t,dom,hi,cost⟩,_⟩ := Table.witness.mp price
  have ht := hs.dominates dom
  refine ⟨i,t,ht,dom,hi,cost,fun b => ?_⟩
  obtain ⟨ok,eq⟩ := ht.real_words hi b
  have hw := hs.shortest b
  refine ⟨ok,hw.1,?_⟩
  rw [eq,hw.2.1,← ht.2.2.1]
  cases b
  · exact dom.2.2.2.1
  · exact dom.2.2.2.2

end Child

abbrev Requests (C : K → Child E) := ∀ k, (C k).Request
def roles (C : K → Child E) (k : K) := (C k).role
def fixed (C : K → Child E) (s : Requests C) : Words K := fun k => (C k).fixed (s k)
def actual (z : K → Item E) : Words K := fun k => side (z k)

def Fits (C : K → Child E) (s : Requests C) := ∀ k, (C k).Fits (s k)
def Supplies (C : K → Child E) (s : Requests C) (z : K → Item E) :=
  ∀ k, Item.realizes (C k).family (z k) (s k)
def Priced (C : K → Child E) (s : Requests C) (n : K → Nat) :=
  ∀ k, (C k).fee (s k) = some (n k)

variable {C : K → Child E} {s : Requests C} {z : K → Item E} {n : K → Nat}

theorem Fits.size (h : Fits C s) (k : K) (b : Bank) : (fixed C s k b).length ≤ 9 := by
  have slots (t) : Frozen.slots t ≤ 9 := by cases t <;> decide
  exact Nat.le_trans ((h k).shortest b).2.2.1 (slots _)

theorem compress_all (h : Fits C s) (hz : Supplies C s z) :
    ∃ n, Priced C s n ∧ (∀ k, n k ≤ Item.cost (z k)) ∧
      ImprovesAll (roles C) (fixed C s) (actual z) := by
  have aux (k) := Child.compress (h k) (hz k)
  obtain ⟨n,hn⟩ := Classical.axiomOfChoice (fun k => (aux k).1)
  exact ⟨n,fun k => (hn k).1,fun k => (hn k).2,fun k => (aux k).2⟩

theorem restore_all (h : Fits C s) (price : Priced C s n) :
    ∃ (z : K → Item E) (t : Requests C), Fits C t ∧
      (∀ k, (t k).DominatesState (s k)) ∧ Supplies C t z ∧
      (∀ k, Item.cost (z k) = n k) ∧ ImprovesAll (roles C) (actual z) (fixed C s) := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (fun k => Child.restore (h k) (price k))
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice hz
  exact ⟨z,t,fun k => (ht k).1,fun k => (ht k).2.1,fun k => (ht k).2.2.1,
    fun k => (ht k).2.2.2.1,fun k => (ht k).2.2.2.2⟩

end ConvexOrthogonal.Oracle
