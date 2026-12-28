import ConvexOrthogonal.GeneralBiconnected.StateCompatibility

/-! §5.1 le:closed-transitions. Actual scans on the finite state
domains. Values of incoming tables outside their domains are arbitrary.
We compare at every finite budget, which also handles infinity. -/
namespace ConvexOrthogonal
namespace Table
variable {X Y D : Type} {u v : PoleSpec D}

def Reads (R : X → X → Prop) (small : X → Prop) (C M : X → Cost) : Prop :=
  ∀ x, small x → ∀ n, Below (M x) n ↔ ∃ z, R z x ∧ Below (C z) n

abbrev Closed (C M : State u v → Cost) :=
  Reads State.DominatesState State.ThreeCapState C M

theorem closed_iff {C M : State u v → Cost} :
    Closed C M ↔ ∀ s, s.ThreeCapState → M s = State.dominanceTable C s := by
  constructor
  · intro h s hs
    exact Table.ext (fun n => (h s hs n).trans dominance_below.symm)
  · intro h s hs n
    rw [h s hs]
    exact dominance_below

theorem Reads.pair {R : X → X → Prop} {S : Y → Y → Prop}
    {sm : X → Prop} {sn : Y → Prop} {A A' : X → Cost} {B B' : Y → Cost}
    (a : Reads R sm A A') (b : Reads S sn B B') :
    Reads (fun z k => R z.1 k.1 ∧ S z.2 k.2) (fun k => sm k.1 ∧ sn k.2)
      (paired A B) (paired A' B') := by
  intro x hx n
  rw [paired,Plane.Removal.sumCost_below]
  constructor
  · rintro ⟨i,j,h₁,h₂,le⟩
    obtain ⟨p,hp,lp⟩ := (a _ hx.1 i).mp h₁
    obtain ⟨q,hq,lq⟩ := (b _ hx.2 j).mp h₂
    exact ⟨(p,q),⟨hp,hq⟩,Plane.Removal.sumCost_below.mpr ⟨i,j,lp,lq,le⟩⟩
  · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,le⟩
    obtain ⟨i,j,h₁,h₂,le⟩ := Plane.Removal.sumCost_below.mp le
    exact ⟨i,j,(a _ hx.1 i).mpr ⟨p,hp,h₁⟩,(b _ hx.2 j).mpr ⟨q,hq,h₂⟩,le⟩

variable [DecidableEq D]

theorem relax_closed (C : State u v → Cost) : Closed C (Enumeration.relax C) :=
  closed_iff.mpr (fun _ _ => Enumeration.relax_correct _ _)

/-- It suffices to check a local replacement lemma and inheritance of
the three-cap domain. No joint realizability condition on states is used. -/
theorem join_closed {R : X → X → Prop} {S : Y → Y → Prop}
    {sm : X → Prop} {sn : Y → Prop} {A A' : X → Cost} {B B' : Y → Cost}
    {xs : List X} {ys : List Y} (allX : ∀ x, x ∈ xs) (allY : ∀ y, y ∈ ys)
    (test : State u v → X → Y → Bool) (ok : X → Y → State u v → Prop)
    (ht : ∀ s x y, test s x y = true ↔ ok x y s)
    (rx : ∀ x, R x x) (ry : ∀ y, S y y)
    (step : ∀ {x y s x' y'}, ok x y s → R x' x → S y' y →
      ∃ t, ok x' y' t ∧ t.DominatesState s)
    (small : ∀ {x y s}, ok x y s → s.ThreeCapState → sm x ∧ sn y)
    (a : Reads R sm A A') (b : Reads S sn B B') :
    Closed (fun s => join xs ys (test s) A B)
      (Enumeration.relax (fun s => join xs ys (test s) A' B')) := by
  intro s cap n
  rw [Enumeration.relax_correct,State.dominanceTable,dominance_below]
  constructor
  · rintro ⟨q,dq,hq⟩
    obtain ⟨x,_,y,_,h,i,j,lx,ly,le⟩ := join_below.mp hq
    have accept := (ht q x y).mp h
    obtain ⟨sx,sy⟩ := small accept (State.three_cap_of_dominates dq cap)
    obtain ⟨x',dx,lx'⟩ := (a x sx i).mp lx
    obtain ⟨y',dy,ly'⟩ := (b y sy j).mp ly
    obtain ⟨t,ok',dt⟩ := step accept dx dy
    exact ⟨t,State.dominates_trans dt dq,join_below.mpr
      ⟨x',allX _,y',allY _,(ht t x' y').mpr ok',i,j,lx',ly',le⟩⟩
  · rintro ⟨q,dq,hq⟩
    obtain ⟨x,hx,y,hy,h,i,j,lx,ly,le⟩ := join_below.mp hq
    obtain ⟨sx,sy⟩ := small ((ht q x y).mp h) (State.three_cap_of_dominates dq cap)
    exact ⟨q,dq,join_below.mpr ⟨x,hx,y,hy,h,i,j,(a x sx i).mpr ⟨x,rx x,lx⟩,
      (b y sy j).mpr ⟨y,ry y,ly⟩,le⟩⟩

variable {au av bu bv cu cv : PoleSpec D}

theorem series_closed {A A' : State u av → Cost} {B B' : State bu v → Cost}
    (a : Closed A A') (b : Closed B B') :
    Closed (Enumeration.series A B)
      (Enumeration.relax (Enumeration.series A' B')) :=
  join_closed Enumeration.mem_all Enumeration.mem_all Series.testPair Series.Accepted
    Series.testPair_iff State.dominates_refl State.dominates_refl Series.Accepted.improve
    Series.Accepted.children a b

theorem parallel_closed {A A' : State au av → Cost} {B B' : State bu bv → Cost}
    (a : Closed A A') (b : Closed B B') :
    Closed (u := u) (v := v) (Parallel.compute A B)
      (Enumeration.relax (Parallel.compute A' B')) :=
  join_closed Enumeration.mem_all Enumeration.mem_all Parallel.testPair Parallel.Accepted
    Parallel.testPair_iff State.dominates_refl State.dominates_refl Parallel.Accepted.improve
    Parallel.Accepted.children a b

theorem triple_closed {A A' : State au av → Cost} {B B' : State bu bv → Cost}
    {C C' : State cu cv → Cost} (a : Closed A A') (b : Closed B B') (c : Closed C C') :
    Closed (u := u) (v := v) (Triple.compute A B C)
      (Enumeration.relax (Triple.compute A' B' C')) := by
  unfold Triple.compute
  apply join_closed (R := fun t q => State.DominatesState t.1 q.1 ∧ State.DominatesState t.2 q.2)
    (sm := fun x => State.ThreeCapState x.1 ∧ State.ThreeCapState x.2)
    _ Enumeration.mem_all _ (fun x z => Triple.Accepted x.1 x.2 z)
    (fun s x z => Triple.test_iff s x.1 x.2 z) _ State.dominates_refl _ _ (a.pair b) c
  · exact fun x => List.mem_flatMap.mpr ⟨x.1,Enumeration.mem_all _,
      List.mem_map.mpr ⟨x.2,Enumeration.mem_all _,rfl⟩⟩
  · exact fun x => ⟨State.dominates_refl _,State.dominates_refl _⟩
  · intro x z s y w ok h g
    exact ok.improve h.1 h.2 g
  · intro x z s ok cap
    obtain ⟨h,i,j⟩ := ok.children cap
    exact ⟨⟨h,i⟩,j⟩

end Table
end ConvexOrthogonal
