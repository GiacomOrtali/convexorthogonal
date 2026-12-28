import ConvexOrthogonal.SeriesParallel.CompactTrace
import ConvexOrthogonal.SeriesParallel.RecoverOrders

/-!
§4.5 th:28. Select one minimizing order, then minimize over the
states in that order. Each recursive result is requested once.
All tests operate on bounded state or word data.
-/
namespace ConvexOrthogonal.Recover.Compact
open Table Region
variable {E : Type} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}
    {P Q R F : Region E} {n : Nat} {s : State u v}

def pickOrder (x : Cost) {xs : List Cost} (h : some n ∈ x :: xs)
    (X : x = some n → Choice E F s n) (Y : some n ∈ xs → Choice E F s n) : Choice E F s n :=
  if e : x = some n then X e else Y ((List.mem_cons.mp h).resolve_left (Ne.symm e))

variable [DecidableEq E]

def series (tracks : Two P Q)
    (dx : Separate u w) (dy : Separate w' v) (A : State u w → Cost) (B : State w' v → Cost)
    (X : Back P A) (Y : Back Q B) :
    Back (Region.series P Q w w') (Enumeration.series A B) := by
  intro s n h
  let t := pair (Enumeration.all u w) (Enumeration.all w' v) (Series.testPair s) A B h
  exact .series tracks dx dy (X t.x _ t.costs.left) (Y t.y _ t.costs.right)
    ((Series.testPair_iff ..).mp t.ok) t.costs.cost

def parallel (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : Back P A) (Y : Back Q B)
    (inc : Incl (Region.parallel P Q ua va ub vb u v) F) :
    Back F (Parallel.compute (u:=u) (v:=v) A B) := by
  intro s n h
  let t := pair (Enumeration.all ua va) (Enumeration.all ub vb) (Parallel.testPair s) A B h
  exact .parallel inc tracks dx dy (X t.x _ t.costs.left) (Y t.y _ t.costs.right)
    ((Parallel.testPair_iff ..).mp t.ok) t.costs.cost

def triple (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : Back P A) (Y : Back Q B) (Z : Back R C)
    (inc : Incl (Region.triple P Q R ua va ub vb uc vc u v) F) :
    Back F (Triple.compute (u:=u) (v:=v) A B C) := by
  intro s n h
  let t := pair ((Enumeration.all ua va).flatMap fun x => (Enumeration.all ub vb).map (x,·))
    (Enumeration.all uc vc) (fun p z => Triple.test s p.1 p.2 z) (Table.paired A B) C h
  let xy := splitCost (A t.x.1) (B t.x.2) t.costs.left
  exact .triple inc tracks dx dy dz (X t.x.1 _ xy.left) (Y t.x.2 _ xy.right)
    (Z t.y _ t.costs.right) ((Triple.test_iff ..).mp t.ok) (by rw [xy.cost,t.costs.cost])

def both (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : Back P A) (Y : Back Q B) :
    Back (Region.both P Q ua va ub vb u v) (Parallel.bothOrders (u:=u) (v:=v) A B) := by
  intro s n h
  unfold Parallel.bothOrders at h
  exact pickOrder _ (attained h) (parallel tracks dx dy A B X Y (fun _ _ _ a => .inl a) s n)
    (fun h => parallel tracks.swap dy dx B A Y X (fun _ _ _ a => .inr a) s n
      (List.mem_singleton.mp h).symm)

def six (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : Back P A) (Y : Back Q B) (Z : Back R C) :
    Back (Region.six P Q R ua va ub vb uc vc u v)
      (Triple.sixOrders (u:=u) (v:=v) A B C) := by
  intro s n h
  unfold Triple.sixOrders at h
  exact pickOrder _ (attained h)
      (triple tracks dx dy dz A B C X Y Z (fun _ _ _ a => .inl a) s n) fun h =>
    pickOrder _ h (triple tracks.tail dx dz dy A C B X Z Y
      (fun _ _ _ a => .inr (.inl a)) s n) fun h =>
    pickOrder _ h (triple tracks.head dy dx dz B A C Y X Z
      (fun _ _ _ a => .inr (.inr (.inl a))) s n) fun h =>
    pickOrder _ h (triple tracks.head.tail dy dz dx B C A Y Z X
      (fun _ _ _ a => .inr (.inr (.inr (.inl a)))) s n) fun h =>
    pickOrder _ h (triple tracks.tail.head dz dx dy C A B Z X Y
      (fun _ _ _ a => .inr (.inr (.inr (.inr (.inl a))))) s n) fun h =>
      triple tracks.head.tail.head dz dy dx C B A Z Y X
        (fun _ _ _ a => .inr (.inr (.inr (.inr (.inr a))))) s n (List.mem_singleton.mp h).symm

end ConvexOrthogonal.Recover.Compact
