import ConvexOrthogonal.SeriesParallel.Traversal

/-! §4.5 le:all-tables. Running the postorder once from any Q-leaf
suffices. Reversing the list and flipping the directions gives the
other sweep. No sorting, tree weights or membership tests occur in
the construction. -/
namespace ConvexOrthogonal.SPQR.Traversal
open Direction
variable {N : Type} {T : Tree N} (t : Traversal T)

def order (k : Nat) (d : Direction T) :=
  let u := t.up k d
  u ++ u.reverse.map flip

/-- Traversal calls and wire visits, plus one cell per element in
each of reverse, map and append. The node count is supplied. -/
def steps (k : Nat) (d : Direction T) :=
  t.work k d + 3 * (t.up k d).length

theorem sweeps (k : Nat) (d : Direction T) :
    (t.order k d).Pairwise Ready ∧ (t.order k d).Nodup ∧
    (∀ i ∈ t.up k d, ¬i.contains d.dst) ∧
    (∀ i ∈ (t.up k d).reverse.map flip, i.contains d.dst) := by
  have up : ∀ i ∈ t.up k d, ¬i.contains d.dst :=
    fun i hi e => T.bridge d.edge (t.subset hi e)
  have down : ∀ i ∈ (t.up k d).reverse.map flip, i.contains d.dst := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact flip_side.mpr (up _ (List.mem_reverse.mp hj))
  have ok : (t.up k d).Pairwise Ready :=
    (t.ordered k d).imp (fun h e => h (e.subset Tree.side_start))
  have nd : (t.up k d).Nodup := (t.ordered k d).imp (by
    intro i j h e
    subst j
    exact h Tree.side_start)
  refine ⟨List.pairwise_append.mpr ⟨ok,List.pairwise_map.mpr (List.pairwise_reverse.mpr ?_),?_⟩,
    List.nodup_append.mpr ⟨nd,List.pairwise_map.mpr (List.pairwise_reverse.mpr ?_),?_⟩,up,down⟩
  · apply ok.imp
    intro a b h e
    exact h ⟨e.1.symm,Ne.symm e.2⟩
  · intro i hi j hj e
    exact up i hi (e.subset (down j hj))
  · apply nd.imp
    intro a b h e
    exact h (congrArg Direction.flip e).symm
  · intro i hi j hj e
    subst j
    exact up i hi (down i hj)

theorem order_length (k : Nat) (d : Direction T) :
    (t.order k d).length = 2*(t.up k d).length := by
  simp only [order,List.length_append,List.length_reverse,List.length_map,Nat.two_mul]

variable {ns : List N} (all : ∀ n, n ∈ ns)

private theorem depth (ns : List N) (d : Direction T) : weight ns d < ns.length+1 := by
  exact Nat.lt_succ_of_le List.countP_le_length

include all in
theorem steps_eq (d : Direction T) :
    t.steps (ns.length+1) d + 1 = 5*(t.up (ns.length+1) d).length := by
  have := t.work_eq all (depth ns d)
  unfold steps
  omega

private theorem leaf_side {d : Direction T}
    (leaf : ∀ x, T.adj d.dst x → x = d.src) {n : N} (ne : n ≠ d.dst) :
    d.contains n := by
  obtain ⟨x,hx,h⟩ := (Tree.branches (T:=T) (a:=d.dst) n).resolve_left ne
  have eq := leaf x (T.symm hx)
  subst x
  exact h

include all in
theorem full {d : Direction T} (leaf : ∀ x, T.adj d.dst x → x = d.src)
    (i : Direction T) : i ∈ t.order (ns.length+1) d := by
  have first (j : Direction T) (h : ¬ j.contains d.dst) :
      j ∈ t.up (ns.length+1) d :=
    t.covers all (depth ns d) (T.bridge d.edge) h
      (leaf_side leaf (fun e => h (e ▸ (show j.contains j.src from Tree.side_start))))
  rw [order,List.mem_append]
  by_cases h : i.contains d.dst
  · exact .inr (List.mem_map.mpr ⟨i.flip,List.mem_reverse.mpr
      (first _ (fun g => flip_side.mp g h)),rfl⟩)
  · exact .inl (first i h)

end ConvexOrthogonal.SPQR.Traversal
