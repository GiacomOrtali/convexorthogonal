import ConvexOrthogonal.SeriesParallel.Schedule

/-!
§4.5 le:all-tables. An executable postorder for directed messages.
The tree is accessed through the incoming wires at a gate. Fuel
counts recursion depth and is never used for repeated passes.
The accumulator implementation constructs one list cell per visit.
-/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N : Type} {T : Tree N}

structure Traversal (T : Tree N) where
  children : Direction T → List (Direction T)
  exact_children : ∀ d c, c ∈ children d ↔ d.Child c
  distinct : ∀ d, (children d).Nodup

namespace Traversal
variable (t : Traversal T)

def post : Nat → Direction T → List (Direction T) → List (Direction T)
  | 0, _, acc => acc
  | k+1, d, acc => (t.children d).foldr (fun c l => post k c l) (d :: acc)

def up (k : Nat) (d : Direction T) := t.post k d []

/-- One call, including at a fuel cutoff, and one step per wire
visited by the fold. Each invocation obtains its children once. -/
def work : Nat → Direction T → Nat
  | 0, _ => 1
  | k+1, d =>
    1 + ((t.children d).map (fun c => work k c + 1)).sum

theorem post_eq (k : Nat) (d : Direction T) (acc : List (Direction T)) :
    t.post k d acc = t.up k d ++ acc := by
  induction k generalizing d acc with
  | zero => rfl
  | succ k ih =>
    unfold up
    simp only [post]
    generalize t.children d = l
    induction l with
    | nil => rfl
    | cons c cs h =>
      rw [List.foldr_cons,List.foldr_cons,ih,ih, h,List.append_assoc]

theorem up_succ (k : Nat) (d : Direction T) :
    t.up (k+1) d = ((t.children d).flatMap (t.up k)) ++ [d] := by
  rw [up,post]
  generalize t.children d = l
  induction l with
  | nil => rfl
  | cons c cs h => rw [List.foldr_cons,post_eq,h,List.flatMap_cons,List.append_assoc]

theorem subset {k : Nat} {d i : Direction T} (hi : i ∈ t.up k d) {x : N}
    (hx : i.contains x) : d.contains x := by
  induction k generalizing d with
  | zero => simp [up,post] at hi
  | succ k ih =>
    rw [up_succ,List.mem_append,List.mem_singleton] at hi
    rcases hi with h|rfl
    · obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp h
      exact ((t.exact_children d c).mp hc).subset (ih m)
    · exact hx

private theorem siblings {d c b : Direction T} (hc : d.Child c) (hb : d.Child b)
    (ne : c ≠ b) {x : N} (h : c.contains x) (g : b.contains x) : False := by
  have exc : ¬c.contains d.src := hc.strict
  have exb : ¬b.contains d.src := hb.strict
  have a := c.edge
  have e := b.edge
  unfold contains at h g
  rw [hc.1] at a h
  rw [hb.1] at e g
  exact ne (eq_of_src exc exb (Tree.unique_child a e h g))

/-- No earlier subtree contains the source of a later message. -/
theorem ordered (k : Nat) (d : Direction T) :
    (t.up k d).Pairwise (fun i j => ¬i.contains j.src) := by
  induction k generalizing d with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [up_succ]
    refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr
      ⟨fun c _ => ih c, (t.distinct d).imp_of_mem ?_⟩,List.pairwise_singleton ..,?_⟩
    · intro a b ha hb ne i hi j hj hc
      exact siblings ((t.exact_children d a).mp ha) ((t.exact_children d b).mp hb)
        ne (t.subset hi hc) (t.subset hj Tree.side_start)
    · intro i hi j hj hc
      have eq := List.mem_singleton.mp hj
      subst j
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hi
      exact ((t.exact_children d a).mp ha).strict (t.subset hm hc)

variable {ns : List N} (all : ∀ n, n ∈ ns)

private theorem next {d : Direction T} {n : N} (h : d.contains n)
    (ne : n ≠ d.src) : ∃ c, d.Child c ∧ c.contains n := by
  obtain ⟨x,hx,c⟩ := (Tree.branches (T := T) (a := d.src) n).resolve_left ne
  exact ⟨⟨x,d.src,hx⟩,⟨rfl,fun e => Tree.disjoint d.edge h (e ▸ c)⟩,c⟩

include all in
theorem covers {k : Nat} {d i : Direction T} (fuel : weight ns d < k)
    {r : N} (dr : ¬d.contains r) (ir : ¬i.contains r) (hi : d.contains i.src) :
    i ∈ t.up k d := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [up_succ,List.mem_append,List.mem_singleton]
    by_cases e : i.src = d.src
    · exact .inr (eq_of_src ir dr e)
    obtain ⟨c,hc,m⟩ := next hi e
    have := hc.smaller ns (all _)
    exact .inl (List.mem_flatMap.mpr ⟨c,(t.exact_children d c).mpr hc,
      ih (d:=c) (by omega) (fun h => dr (hc.subset h)) m⟩)

include all in
theorem work_eq {k : Nat} {d : Direction T} (fuel : weight ns d < k) :
    t.work k d + 1 = 2*(t.up k d).length := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [work,up_succ,List.length_append,List.length_flatMap,List.length_singleton]
    have aux (l : List (Direction T)) (sub : ∀ c ∈ l, d.Child c) :
        (l.map (fun c => t.work k c + 1)).sum =
          2*(l.map (fun c => (t.up k c).length)).sum := by
      induction l with
      | nil => rfl
      | cons c cs h =>
        have a := (sub c (by simp)).smaller ns (all _)
        have b := h (fun i hi => sub i (List.mem_cons_of_mem _ hi))
        simp only [List.map_cons,List.sum_cons]
        rw [b,ih (d:=c) (by omega)]
        omega
    rw [aux _ (fun c h => (t.exact_children d c).mp h)]
    omega

end Traversal
end ConvexOrthogonal.SPQR
