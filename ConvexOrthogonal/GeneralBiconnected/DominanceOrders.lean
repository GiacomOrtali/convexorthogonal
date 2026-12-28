import ConvexOrthogonal.GeneralBiconnected.DominanceRecover

/-! §5.6. Choose one minimizing P permutation before recursing. -/
namespace ConvexOrthogonal.Recover.Dominance
open Table Region Plane.Removal
variable {E : Type} {u v ua va ub vb uc vc : PoleSpec (Dart E)}
  {P Q R : Region E} {n : Nat} {s : State u v}

def first (x : Cost) {xs : List Cost} (h : some n ∈ x :: xs)
    (X : x = some n → Answer P s n) (Y : some n ∈ xs → Answer Q s n) :
    Answer (either P Q) s n :=
  if e : x = some n then
    let a := X e
    let r := a.built
    ⟨a.actual,a.dom,r.G,r.p,.inl r.member,r.state,r.cost⟩
  else
    let a := Y ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    let r := a.built
    ⟨a.actual,a.dom,r.G,r.p,.inr r.member,r.state,r.cost⟩

variable [DecidableEq E]

def both (tracks : Two P Q)
    (dx : Separate ua va) (dy : Separate ub vb) (A : State ua va → Cost) (B : State ub vb → Cost)
    (X : Read P A) (Y : Read Q B) :
    Read (Region.both P Q ua va ub vb u v) (Parallel.bothOrders (u:=u) (v:=v) A B) := by
  intro s small n h
  unfold Parallel.bothOrders at h
  exact first _ (attained h) (parallel tracks dx dy A B X Y s small n)
    (fun h => parallel tracks.swap dy dx B A Y X s small n
      (List.mem_singleton.mp h).symm)

def six (tracks : Three P Q R)
    (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
    (A : State ua va → Cost) (B : State ub vb → Cost) (C : State uc vc → Cost)
    (X : Read P A) (Y : Read Q B) (Z : Read R C) :
    Read (Region.six P Q R ua va ub vb uc vc u v)
      (Triple.sixOrders (u:=u) (v:=v) A B C) := by
  intro s small n h
  unfold Triple.sixOrders at h
  exact first _ (attained h) (triple tracks dx dy dz A B C X Y Z s small n) fun h =>
    first _ h (triple tracks.tail dx dz dy A C B X Z Y s small n) fun h =>
    first _ h (triple tracks.head dy dx dz B A C Y X Z s small n) fun h =>
    first _ h (triple tracks.head.tail dy dz dx B C A Y Z X s small n) fun h =>
    first _ h (triple tracks.tail.head dz dx dy C A B Z X Y s small n) fun h =>
      triple tracks.head.tail.head dz dy dx C B A Z Y X s small n (List.mem_singleton.mp h).symm

end ConvexOrthogonal.Recover.Dominance
