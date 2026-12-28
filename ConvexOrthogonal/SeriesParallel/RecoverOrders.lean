import ConvexOrthogonal.SeriesParallel.RecoverJoins

/-! §4.5. Recover the first order attaining the recorded minimum,
then visit exactly the children of that order. -/
namespace ConvexOrthogonal.Recover
open Table Region Plane.Removal
variable {E : Type} {u v ua va ub vb uc vc : PoleSpec (Dart E)}
  {P Q R : Region E} {a b c : List E} {n : Nat} {s : State u v}

def first (x : Cost) {xs : List Cost} (h : some n ∈ x :: xs)
    (X : x = some n → Built P s n) (Y : some n ∈ xs → Built Q s n) : Built (either P Q) s n :=
  if e : x = some n then
    let r := X e
    ⟨r.G,r.p,.inl r.member,r.state,r.cost⟩
  else
    let r := Y ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    ⟨r.G,r.p,.inr r.member,r.state,r.cost⟩

theorem attained {xs : List Cost} (h : best xs id = some n) : some n ∈ xs := by
  obtain ⟨x,hx,e⟩ := memBest h
  exact (show x = some n from e) ▸ hx

variable [DecidableEq E]

def both (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : ReadBack P A) (Y : ReadBack Q B) :
    ReadBack (Region.both P Q ua va ub vb u v) (Parallel.bothOrders (u:=u) (v:=v) A B) := by
  intro s n h
  unfold Parallel.bothOrders at h
  exact first _ (attained h) (parallel tracks dx dy A B X Y s n)
    (fun h => parallel tracks.swap dy dx B A Y X s n
      (List.mem_singleton.mp h).symm)

def six (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : ReadBack P A) (Y : ReadBack Q B) (Z : ReadBack R C) :
    ReadBack (Region.six P Q R ua va ub vb uc vc u v)
      (Triple.sixOrders (u:=u) (v:=v) A B C) := by
  intro s n h
  unfold Triple.sixOrders at h
  exact first _ (attained h) (triple tracks dx dy dz A B C X Y Z s n) fun h =>
    first _ h (triple tracks.tail dx dz dy A C B X Z Y s n) fun h =>
    first _ h (triple tracks.head dy dx dz B A C Y X Z s n) fun h =>
    first _ h (triple tracks.head.tail dy dz dx B C A Y Z X s n) fun h =>
    first _ h (triple tracks.tail.head dz dx dy C A B Z X Y s n) fun h =>
      triple tracks.head.tail.head dz dy dx C B A Z Y X s n (List.mem_singleton.mp h).symm

end ConvexOrthogonal.Recover
