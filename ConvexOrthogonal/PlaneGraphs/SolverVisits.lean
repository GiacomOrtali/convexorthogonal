import ConvexOrthogonal.PlaneGraphs.SolverTape

/-! §§3.4 and 6. Record visits for the two files and a transfer.
Charge the index lists anew even when already available. -/
namespace ConvexOrthogonal.Flow.Network
variable {X Y V A : Type}

namespace Listing
theorem plus_count (x : Listing X) (y : Listing Y) :
    (x.plus y).xs.length = x.xs.length + y.xs.length := by simp [plus]

theorem plus_work (x : Listing X) (y : Listing Y) :
    (x.plus y).visits = x.visits + y.visits + 2*x.xs.length + y.xs.length := rfl

theorem select_count (x : Listing X) (p : X → Prop) [DecidablePred p] :
    (x.select p).xs.length ≤ x.xs.length := List.length_filterMap_le _ _

theorem select_work (x : Listing X) (p : X → Prop) [DecidablePred p] :
    (x.select p).visits = x.visits + 2*x.xs.length := rfl
end Listing

namespace File
variable (F : File V A)

def prepare : ℕ :=
  let p := F.split
  p.vertices.visits + p.arcs.visits + p.circle.vertices.visits +
    2*p.circle.arcs.visits + p.visits

theorem prepare_eq :
    F.prepare = 4*F.vertices.visits + 10*F.arcs.visits +
      16*F.vertices.xs.length + 35*F.arcs.xs.length + 3 := by
  simp only [prepare,visits,pack,Listing.tab,List.length_map,circle,split,
    Listing.plus_work,Listing.plus_count,List.length_cons,List.length_nil]
  omega

theorem tree_bound [DecidableEq V] (r : V) (parent : {v // v ≠ r} → V)
    (B M : ℤ) :
    (F.tree r parent B M).prepare ≤
      24*F.vertices.visits + 10*F.arcs.visits +
      176*F.vertices.xs.length + 55*F.arcs.xs.length + 3 := by
  have := F.vertices.select_count (fun v => v ≠ r)
  rw [prepare_eq]
  simp only [tree,Listing.plus_work,Listing.plus_count,Listing.select_work]
  omega

end File
end ConvexOrthogonal.Flow.Network
