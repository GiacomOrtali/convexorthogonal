import ConvexOrthogonal.SeriesParallel.RecoverOrders
import ConvexOrthogonal.GeneralBiconnected.StateCompatibility

/-! §§5.1 and 5.6. Constructive backtracking through a dominance
minimum. The selected representation can have a strictly better
state than requested. Its numerical cost must still match exactly. -/
namespace ConvexOrthogonal.Recover.Dominance
open Table Region Plane.Removal
variable {E : Type} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}
    {P Q R : Region E} {s : State u v} {n : Nat}

structure Answer (P : Region E) (s : State u v) (n : Nat) where
  actual : State u v
  dom : actual.DominatesState s
  built : Built P actual n

abbrev Read (P : Region E) (A : State u v → Cost) :=
  ∀ s, s.ThreeCapState → ∀ n, A s = some n → Answer P s n

def edge (d : Dart E) (hu : u.inside = [d]) (hv : v.inside = [d.twin]) :
    Read (ConvexOrthogonal.Q.region d) (Chain.entry (u:=u) (v:=v) 3 0) := by
  intro s _ n h
  let w := pick (Chain.words 7) (fun w => Chain.Accepts 4 s w ∧ w.length = n) (by
    obtain ⟨w,ok,l,e⟩ := Chain.mem_costs.mp (List.min?_eq_some_iff.mp h).1
    exact ⟨w,(Chain.mem_words ..).mpr (by omega),
      ⟨(Chain.bounded_four ..).mpr ok.1.1,(Chain.bounded_four ..).mpr ok.2.1.1,ok.2.2⟩,e⟩)
  let p := ConvexOrthogonal.Q.build d w.val w.property.2.1
  refine ⟨s,s.dominates_refl,_,p,⟨rfl,rfl,rfl⟩,ConvexOrthogonal.Q.state hu hv w.property.2.1,?_⟩
  have eq : p.L = w.val := by
    rcases d with ⟨_,b⟩
    cases b
    · exact (List.append_nil _).trans (bar_bar _)
    · exact List.append_nil _
  rw [(ConvexOrthogonal.Q.expose (d:=d) (p:=p) ⟨rfl,rfl,rfl⟩).2,eq,w.property.2.2]

variable [DecidableEq E]

def finish (A : State u v → Cost) (read : Read P A) :
    Read P (Rows.read (Plan.finish true A)) := by
  intro q small n val
  rw [Plan.finish,Rows.read_write true _ _ (fun _ => small),ite_eq_left rfl] at val
  let s := argmin (Enumeration.all u v)
    (fun s => if s.DominatesState q then A s else none) val
  have ok : s.val.DominatesState q ∧ A s.val = some n := by
    have e := s.property.2
    split at e
    · exact ⟨by assumption,e⟩
    · contradiction
  let a := read s.val (State.three_cap_of_dominates ok.1 small) n ok.2
  exact ⟨a.actual,State.dominates_trans a.dom ok.1,a.built⟩

def choose (q : State u v) (test : State u v → Bool)
    (ex : ∃ t, test t ∧ t.DominatesState q) :=
  pick (Enumeration.all u v) (fun t => test t ∧ t.DominatesState q) (by
    obtain ⟨t,h⟩ := ex
    exact ⟨t,Enumeration.mem_all t,h⟩)

def series (tracks : Two P Q)
    (dx : Separate u w) (dy : Separate w' v) (A : State u w → Cost) (B : State w' v → Cost)
    (X : Read P A) (Y : Read Q B) :
    Read (Region.series P Q w w') (Enumeration.series A B) := by
  intro s small n h
  let t := pair (Enumeration.all u w) (Enumeration.all w' v) (Series.testPair s) A B h
  have ok := (Series.testPair_iff ..).mp t.ok
  let x := X t.x (ok.children small).1 _ t.costs.left
  let y := Y t.y (ok.children small).2 _ t.costs.right
  let z := choose s (fun a => Series.testPair a x.actual y.actual) (by
    obtain ⟨a,ha,da⟩ := ok.improve x.dom y.dom
    exact ⟨a,(Series.testPair_iff ..).mpr ha,da⟩)
  exact ⟨z.val,z.property.2.2,glueS tracks dx dy x.built y.built
    ((Series.testPair_iff ..).mp z.property.2.1) t.costs.cost⟩

def parallel (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : Read P A) (Y : Read Q B) :
    Read (Region.parallel P Q ua va ub vb u v) (Parallel.compute (u:=u) (v:=v) A B) := by
  intro s small n h
  let t := pair (Enumeration.all ua va) (Enumeration.all ub vb) (Parallel.testPair s) A B h
  have ok := (Parallel.testPair_iff ..).mp t.ok
  let x := X t.x (ok.children small).1 _ t.costs.left
  let y := Y t.y (ok.children small).2 _ t.costs.right
  let z := choose s (fun a => Parallel.testPair a x.actual y.actual) (by
    obtain ⟨a,ha,da⟩ := ok.improve x.dom y.dom
    exact ⟨a,(Parallel.testPair_iff ..).mpr ha,da⟩)
  exact ⟨z.val,z.property.2.2,glueP tracks dx dy x.built y.built
    ((Parallel.testPair_iff ..).mp z.property.2.1) t.costs.cost⟩

def triple (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : Read P A) (Y : Read Q B) (Z : Read R C) :
    Read (Region.triple P Q R ua va ub vb uc vc u v)
      (Triple.compute (u:=u) (v:=v) A B C) := by
  intro s small n h
  let t := pair ((Enumeration.all ua va).flatMap fun x => (Enumeration.all ub vb).map (x,·))
    (Enumeration.all uc vc) (fun p z => Triple.test s p.1 p.2 z) (Table.paired A B) C h
  let xy := splitCost (A t.x.1) (B t.x.2) t.costs.left
  have ok := (Triple.test_iff ..).mp t.ok
  let x := X t.x.1 (ok.children small).1 _ xy.left
  let y := Y t.x.2 (ok.children small).2.1 _ xy.right
  let z := Z t.y (ok.children small).2.2 _ t.costs.right
  let b := choose s (fun a => Triple.test a x.actual y.actual z.actual) (by
    obtain ⟨a,ha,da⟩ := ok.improve x.dom y.dom z.dom
    exact ⟨a,(Triple.test_iff ..).mpr ha,da⟩)
  exact ⟨b.val,b.property.2.2,glue3 tracks dx dy dz x.built y.built z.built
    ((Triple.test_iff ..).mp b.property.2.1) (by rw [xy.cost,t.costs.cost])⟩

end ConvexOrthogonal.Recover.Dominance
