import ConvexOrthogonal.GeneralBiconnected.DirectScan

/-! §5.4. Connect all solver runs to the incoming tables of the
cache, with the same two pole orders at each reference edge. -/
namespace ConvexOrthogonal.SPQR.Mixed.Independent
open External Oracle Table Common Direction Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

variable (S : Solver) (K : Rounder)
    {N E V J : Type} {D : Data N E V} {L : Ports D}
    {W : Plane (Direction D.tree)}
    [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq J]

def node (O : Outputs J L W) (sub : ∀ d : Direction D.tree, Inputs L d) :=
  Group W.edges.toFinset (fun d t => if hd : d ∈ W.edges then
    ∃ x y, rows S K W.edges.length (O.scripts d hd false) (sub d) x ∧
      rows S K W.edges.length (O.scripts d hd true) (sub d) y ∧ t = x+y
    else t = 0)

variable {S K} (hs : VanDenBrand S) (hk : KangPayor K)
include hs hk in
theorem solve_node (O : Outputs J L W) (sub : ∀ d : Direction D.tree, Inputs L d)
    (small : ∀ d hd b, Scripts.Compact (O.scripts d hd b) W.edges.length) :
    ∃ t, node S K O sub t ∧ t ≤ O.trials sub * Machine.componentTime S K (1000*W.edges.length) := by
  apply group (count:=O.count sub)
  intro d mem
  have hd := List.mem_toFinset.mp mem
  simp only [Outputs.count,dite_eq_left hd]
  obtain ⟨x,p,hx⟩ := solve_rows hs hk _ (sub d) (small d hd false)
  obtain ⟨y,r,hy⟩ := solve_rows hs hk _ (sub d) (small d hd true)
  exact ⟨_,⟨x,y,p,r,rfl⟩,by rw [Nat.add_mul]; exact Nat.add_le_add hx hy⟩

variable [DecidableEq N] {ds : List (Direction D.tree)}
    {A : N → Type} [∀ i, DecidableEq (A i)] (I : Machine A D L)
    (B : Skeletons D ds) (s : Slots D.tree) (order : List (Direction D.tree)) (ns : List N)

def Pass (S : Solver) (K : Rounder) (extra t : ℕ) :=
  ∃ cost : N → ℕ,
    (∀ i ∈ rigidNodes D ns, ∀ h,
      node S K (I.outgoing B i h) (I.incoming s order) (cost i)) ∧
    (∑ i ∈ rigidNodes D ns, (cost i + I.directAt B s order i * (extra * B.size i))) = t

include hs hk in
theorem solve_pass (extra : ℕ)
    (small : ∀ i h d hd b, Scripts.Compact ((I.outgoing B i h).scripts d hd b) (B.size i)) :
    ∃ t, Pass I B s order ns S K extra t ∧
      t ≤ I.directFast B s order ns (fun m => Machine.componentTime S K (1000*m)) extra := by
  classical
  have one (i) (hi : i ∈ rigidNodes D ns) :=
    solve_node hs hk (I.outgoing B i (mem_filter.mp hi).2) (I.incoming s order) (small i _)
  choose! cost run le using one
  exact ⟨_,⟨cost,fun i hi _ => run i hi,rfl⟩,
    I.direct_sum B s order ns _ extra cost (fun i hi _ => le i hi)⟩

end ConvexOrthogonal.SPQR.Mixed.Independent
