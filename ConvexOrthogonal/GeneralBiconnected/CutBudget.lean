import ConvexOrthogonal.GeneralBiconnected.CutLocal
import ConvexOrthogonal.GeneralBiconnected.CutVisits

/-! §4.5. Store both orders in an array. Charge vertex and
child-list scans at the actual sizes of the indexed lists. Each
child membership test is billed a complete scan of its message,
even if it stops early. Slot addressing is a separate operation. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) {ds : List (Direction D.tree)}
    {ns : List N} (all : ∀ i, i ∈ ns) (ok : ds.Pairwise Ready)
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (deg : ∀ l ∈ H.vertices, l.length ≤ 4)

include deg in
theorem boundary_bound (c : Cuts D H) (d : Direction D.tree) :
    (c.boundaryList d).length ≤ 6 := by
  rw [boundaryList,List.length_append]
  exact Nat.add_le_add (inner_limit deg (c.named d false)) (inner_limit deg (c.named d true))

private theorem sum_bound {X : Type} (ls : List X) {f : X → ℕ} {m : ℕ} (h : ∀ x, f x ≤ m) :
    (ls.map f).sum ≤ m * ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (h l)

def reads (D : Data N E V) (t : Traversal D.tree) (j : Addresses V) (a : Buckets E)
    (pack : Direction D.tree → List (Dart E)) (d : Direction D.tree) :=
  let v := (row j a (D.endAt d false)).length + (row j a (D.endAt d true)).length
  let look := ((t.children d).map (fun y => 1 + (pack y).length)).sum
  let step := 3 + v * (2 + look)
  let split := 2 + 2 * v * (1 + (pack d).length)
  step + 2 * split + 1

variable [DecidableEq V]
include deg in
theorem reads_bound (c : Cuts D H) (d : Direction D.tree) :
    reads D t j (index j D H) c.boundaryList d ≤ 253 + 56 * (t.children d).length := by
  have v := Nat.add_le_add (row_bound j c deg (D.endAt d false))
    (row_bound j c deg (D.endAt d true))
  have p := sum_bound (t.children d) (f:=fun y => 1 + (c.boundaryList y).length)
    (m:=7) (fun y => Nat.add_le_add (Nat.le_refl _) (boundary_bound deg c y))
  have x := Nat.mul_le_mul v (Nat.add_le_add_left p 2)
  have z := Nat.mul_le_mul (Nat.mul_le_mul_left 2 v)
    (Nat.add_le_add (Nat.le_refl 1) (boundary_bound deg c d))
  dsimp only [reads]
  omega

variable [DecidableEq N] [DecidableEq E] [DecidableEq (Direction D.tree)]
def table (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) {ns : List N} (all : ∀ i, i ∈ ns) {ds : List (Direction D.tree)}
    (ok : ds.Pairwise Ready) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :=
  WireCache.fill (D:=D) s (localPorts j t s c all ok nd full) ds

theorem table_eq (i : Wire D) :
    WireCache.read s (table j t s c all ok nd full) i = some (c.ports i) := by
  rw [table,WireCache.correct s _ full,localPorts_eq]

def charges (D : Data N E V) (H : Plane E) (j : Addresses V) (t : Traversal D.tree)
    (s : Slots D.tree) (ds : List (Direction D.tree)) :=
  let a := index j D H
  let pack := collect D j t s a ds
  j.size + 2*s.size + 4*(darts H.edges).length + (ds.map (reads D t j a pack)).sum

include deg all ok nd full in
theorem linear (c : Cuts D H) (branches : ∀ d, (t.children d).length ≤ 3) :
    charges D H j t s ds ≤ j.size + 2*s.size + 16 * H.vertices.length + 421*ds.length := by
  have h (d) : reads D t j (index j D H) c.boundaryList d ≤ 421 :=
    (reads_bound j t deg c d).trans (by have := branches d; omega)
  dsimp only [charges]
  rw [collect_eq j t s all ok nd full c,darts_length]
  have := c.input.part.max_edges deg
  exact Nat.add_le_add (by omega) (sum_bound ds h)

end ConvexOrthogonal.SPQR.Cuts
