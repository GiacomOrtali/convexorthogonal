import ConvexOrthogonal.GeneralBiconnected.DominanceRecover
import ConvexOrthogonal.GeneralBiconnected.MixedOracle

/-! §5.6. Decoding the chosen flow works for the actual minimizers
returned by recursive calls. We do not pick new witnesses for the
frozen children in the assembly proof. -/
namespace ConvexOrthogonal.Oracle
open Table Common Recover
variable {E K D : Type} {u v : PoleSpec (Dart E)} {q : State u v}
    {A : Layout D K E} {C : K → Child E} {s t : Requests C} {z : K → Item E}

theorem improves_of_supplied (h : Fits C s) (dom : ∀ k, (t k).DominatesState (s k))
    (real : Supplies C t z) : ImprovesAll (roles C) (actual z) (fixed C s) := by
  intro k b
  have ht := (h k).dominates (dom k)
  obtain ⟨ok,eq⟩ := ht.real_words (real k) b
  have hw := (h k).shortest b
  refine ⟨ok,hw.1,?_⟩
  change Dominates (kind (C k).role b) (summary (side (z k) b)) (summary ((C k).fixed (s k) b))
  rw [eq,hw.2.1,← ht.2.2.1]
  cases b
  · exact (dom k).2.2.2.1
  · exact (dom k).2.2.2.2

structure Stored (A : Layout D K E) (q : State u v) (b : Nat) where
  requests : Requests A.child
  fees : K → Nat
  flow : D → Angular
  fit : Fits A.child requests
  price : Priced A.child requests fees
  feasible : (A.network q requests fees).Feasible flow
  cost : (A.network q requests fees).cost flow = (b : Int)
  best : A.candidates q = some b

namespace Stored
variable {b : Nat} {P : Region E} {M : Messages A.child}

theorem exists_of_minimum (h : A.candidates q = some b) : Nonempty (Stored A q b) := by
  obtain ⟨s,n,f,fit,p,fl,e⟩ := (minimum_some.mp h).1
  exact ⟨s,n,f,fit,p,fl,e,h⟩

def resume (x : Stored A q b)
    (F : K → Region E)
    (ok : Correct A.child M) (back : ∀ k, Dominance.Read (F k) (M k)) (k : K) :
    Dominance.Answer (F k) (x.requests k) (x.fees k) :=
  back k _ (x.fit k).2.2.2 _ ((ok.fee x.fit k).trans (x.price k))

def turns (x : Stored A q b) := (A.network q x.requests x.fees).decode x.flow

theorem decoded (x : Stored A q b) (h : A.Indexed q)
    {t : Requests A.child} (dom : ∀ k, (t k).DominatesState (x.requests k))
    (real : Supplies A.child t z) (cost : ∀ k, Item.cost (z k) = x.fees k) :
    A.Checks q x.turns (actual z) ∧ A.realizedCost x.turns z = b := by
  obtain ⟨valid,le⟩ := Choice.sound (h.network _ _) x.feasible
  have im := improves_of_supplied x.fit dom real
  have ok : A.Checks q x.turns (actual z) := (Layout.network_valid.mp valid).restore h im
  have best := x.best
  rw [Layout.optimum h,Layout.witnessCost,minimum_some] at best
  have ht : Fits A.child t := fun k => (x.fit k).dominates (dom k)
  refine ⟨ok,Nat.le_antisymm ?_ (best.2 _ ⟨_,z,t,ht.positioned,real,ok,rfl⟩)⟩
  rw [Layout.bends_eq,x.cost] at le
  rw [Layout.realizedCost,funext cost]
  exact Int.ofNat_le.mp le

/-- All supplied answers come from recursive lookups. The quantified
existence left to the geometry is the simultaneous assembly of these
specific child shapes with the selected gadget sectors. -/
theorem combine (x : Stored A q b) (h : A.Indexed q) (glue : A.Glues q P)
    (F : K → Region E) (same : ∀ k, (A.child k).family = (F k).items)
    (ans : ∀ k, Dominance.Answer (F k) (x.requests k) (x.fees k)) :
    let z : K → Item E := fun k => ⟨(ans k).built.G,(ans k).built.p⟩
    ∃ a : Dominance.Answer P q b, A.Corresponds x.turns z ⟨a.built.G,a.built.p⟩ := by
  intro z
  let t : Requests A.child := fun k => (ans k).actual
  have ht : Fits A.child t := fun k => (x.fit k).dominates (ans k).dom
  have real : Supplies A.child t z := by
    intro k
    rw [same k]
    exact ⟨(ans k).built.member,(ans k).built.state⟩
  obtain ⟨ok,cost⟩ := x.decoded h (fun k => (ans k).dom) real (fun k => (ans k).built.cost)
  obtain ⟨⟨G,p⟩,s,mem,state,dom,_,corr,eq⟩ := glue.restore h ok ht.positioned real
  exact ⟨⟨s,dom,G,p,mem,state,eq.trans cost⟩,corr⟩

end Stored
end ConvexOrthogonal.Oracle
