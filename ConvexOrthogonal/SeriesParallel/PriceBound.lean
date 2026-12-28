import ConvexOrthogonal.SeriesParallel.RecoverOrders
import ConvexOrthogonal.SeriesParallel.RecoverClosure

/-! §4.5 le:all-tables and th:28. All finite entries fit within
seven bends per real edge, also in the three-cap mode. The bounds
concern the actual numbers stored, even for an inconsistent instance
in which some intermediate table is empty. -/
namespace ConvexOrthogonal.Price
open Table Plane.Removal
variable {X Y E D : Type} {u v ua va ub vb uc vc : PoleSpec D}
    {a b c : Nat} {C : X → Cost} {B : Y → Cost}

def Bound (C : X → Cost) (a : Nat) := ∀ x n, C x = some n → n ≤ a

theorem join_bound (xs : List X) (ys : List Y) (test : X → Y → Bool)
    (h : Bound C a) (k : Bound B b) (n : Nat) (val : join xs ys test C B = some n) :
    n ≤ a+b := by
  let z := Recover.pair xs ys test C B val
  rw [← z.costs.cost]
  exact Nat.add_le_add (h _ _ z.costs.left) (k _ _ z.costs.right)

theorem read [DecidableEq D] {r : Rows u v} (h : ∀ s n, (s,some n) ∈ r → n ≤ a) :
    Bound (Rows.read r) a := by
  intro s n
  induction r with
  | nil => simp [Rows.read]
  | cons p l ih =>
    obtain ⟨x,c⟩ := p
    rw [Rows.read]
    split
    · rintro rfl
      exact h x n List.mem_cons_self
    · exact ih (fun s n m => h s n (List.mem_cons_of_mem _ m))

theorem stored {u v : PoleSpec (Dart E)} [DecidableEq E] (three : Bool) {A : State u v → Cost}
    (h : Bound A a) (s : State u v) (n : Nat)
    (m : (s,some n) ∈ Plan.finish three A) : n ≤ a := by
  obtain ⟨q,_,e⟩ := List.mem_map.mp m
  have hh := (Prod.mk.inj e).2
  split at hh
  · obtain ⟨t,_,p⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp hh).1
    split at p
    · exact h t n p
    · contradiction
  · exact h q n hh

variable [DecidableEq D]

theorem both {A : State ua va → Cost} {B : State ub vb → Cost}
    (x : Bound A a) (y : Bound B b) :
    Bound (Parallel.bothOrders (u:=u) (v:=v) A B) (a+b) := by
  intro s n h
  unfold Parallel.bothOrders at h
  have e := Recover.attained h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e
  · exact join_bound _ _ _ x y n e.symm
  · rw [Nat.add_comm]; exact join_bound _ _ _ y x n e.symm

theorem triple {A : State ua va → Cost} {B : State ub vb → Cost} {C : State uc vc → Cost}
    (x : Bound A a) (y : Bound B b) (z : Bound C c) :
    Bound (Triple.compute (u:=u) (v:=v) A B C) (a+b+c) := by
  have pair : Bound (paired A B) (a+b) := by
    intro k n h
    let p := Recover.splitCost (A k.1) (B k.2) h
    rw [← p.cost]
    exact Nat.add_le_add (x _ _ p.left) (y _ _ p.right)
  intro s n h
  exact join_bound _ _ _ pair z n h

theorem six {A : State ua va → Cost} {B : State ub vb → Cost} {C : State uc vc → Cost}
    (x : Bound A a) (y : Bound B b) (z : Bound C c) :
    Bound (Triple.sixOrders (u:=u) (v:=v) A B C) (a+b+c) := by
  intro s n h
  unfold Triple.sixOrders at h
  have e := Recover.attained h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e
  · exact triple x y z s n e.symm
  · have := triple x z y s n e.symm; omega
  · have := triple y x z s n e.symm; omega
  · have := triple y z x s n e.symm; omega
  · have := triple z x y s n e.symm; omega
  · have := triple z y x s n e.symm; omega

variable {u v : PoleSpec (Dart E)} [DecidableEq E]

theorem rows (three : Bool) (t : Plan E u v) :
    ∀ s n, (s,some n) ∈ t.evaluate three → n ≤ 7 * t.edges.length := by
  induction t with
  | edge d h k =>
    rw [Plan.evaluate,Plan.edges]
    apply stored
    intro s n val
    obtain ⟨w,_,l,e⟩ := Chain.mem_costs.mp (List.min?_eq_some_iff.mp val).1
    simp only [List.length_cons,List.length_nil]
    split at l <;> omega
  | series x y _ ih ig =>
    rw [Plan.evaluate,Plan.edges,List.length_append,Nat.mul_add]
    apply stored
    intro s n h
    exact join_bound _ _ _ (read ih) (read ig) n h
  | both x y _ ih ig =>
    rw [Plan.evaluate,Plan.edges,List.length_append,Nat.mul_add]
    exact stored three (both (read ih) (read ig))
  | six x y z _ ih ig ik =>
    rw [Plan.evaluate,Plan.edges,List.length_append,List.length_append,Nat.mul_add,Nat.mul_add]
    exact stored three (six (read ih) (read ig) (read ik))

theorem edge_le (x : Key) (n : Nat) (h : edgeLookup x = some n) : n ≤ 7 := by
  unfold edgeLookup at h
  obtain ⟨w,m,val⟩ := Recover.memBest h
  split at val
  · rw [← Option.some.inj val]
    exact (Chain.mem_words ..).mp m
  · contradiction

theorem project_le (three : Bool) {C : State u v → Cost} (h : Bound C a)
    (x : Plane.Removal.Split) (y : Key) (n : Nat) (e : project three C x y = some n) :
    n ≤ a := by
  unfold project at e
  obtain ⟨q,_,v⟩ := Recover.memBest e
  split at v
  · exact h q n v
  · contradiction

theorem closure (three : Bool) {C : State u v → Cost} (h : Bound C a)
    (n : Nat) (e : sparse edgeLookup (project three C) = some n) :
    n ≤ 7+a := by
  let z := winner _ _ e
  rw [← z.cost]
  exact Nat.add_le_add (edge_le z.x z.i z.left) (project_le three h z.a z.y z.j z.right)

end ConvexOrthogonal.Price
