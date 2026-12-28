import ConvexOrthogonal.GeneralBiconnected.WireCache
import ConvexOrthogonal.GeneralBiconnected.CutCompute

/-! §§2, 5.3. Upper bounds on complete list traversals for
constructing both pole specifications and testing for branching.
The counts charge four full dart filters, both inner lengths,
a degree pass per row, a second pass testing the mark and both
inner memberships for every dart, even in short rows. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (c : Cuts D H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)

def probes (H : Plane E) (u v : PoleSpec (Dart E)) :=
  let m := u.inside.length + v.inside.length
  4 * (darts H.edges).length + m + (H.vertices.map
    (fun l => 1 + l.length + l.length * (m + 1))).sum

private theorem rows_cost {X : Type} (ls : List (List X)) (m : ℕ) :
    (ls.map (fun l => 1 + l.length + l.length * (m + 1))).sum =
      ls.length + ls.flatten.length * (m + 2) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatten_cons,List.length_append]
    ring

include deg in
theorem inner_limit {u : PoleSpec (Dart E)} (h : u.OnGraph H) :
    u.inside.length ≤ 3 := by
  obtain ⟨l,hl,p⟩ := h
  have e := p.length_eq
  rw [List.length_append] at e
  have := deg l hl
  have := List.length_pos_iff.mpr u.outside_ne
  omega

include deg in
theorem probes_limit (c : Cuts D H) (i : Wire D) :
    probes H (c.ports i).1 (c.ports i).2 ≤ 49 * H.vertices.length + 6 := by
  have h := c.all_named i
  have s := Nat.add_le_add (inner_limit deg h.1) (inner_limit deg h.2)
  dsimp only [probes]
  rw [rows_cost,c.input.part.vertices.length_eq,darts_length]
  have e := c.input.part.max_edges deg
  have mul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 e) (Nat.add_le_add_right s 2)
  omega

variable {ns : List N} {ds : List (Direction D.tree)}
    [DecidableEq N] [DecidableEq E] [DecidableEq (Direction D.tree)]
include deg in
theorem cache_budget (c : Cuts D H) (normal : Normalized D ds)
    (nn : ns.Nodup) (all : ∀ i, i ∈ ns) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (s : Addresses N) (t : Addresses E)
    (hn : s.size = ns.length) (he : t.size = H.edges.length)
    {order : List (Direction D.tree)} (p : order.Perm ds) :
    let n := H.vertices.length
    Nearest.touches s t D order H.edges +
      WireCache.visits (fun i => probes H (c.ports i).1 (c.ports i).2) order ≤
      824*n^2 + 108*n := by
  have d := (normal.total c.input nn all nd full ne deg).1
  have cols := (Nearest.quadratic s t c.input normal nn all nd full ne deg hn he p).1
  have cells := WireCache.limit (probes_limit deg c) order
  refine (Nat.add_le_add cols cells).trans ?_
  have n : order.length ≤ 8*H.vertices.length := by have := p.length_eq; omega
  apply (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ n)).trans
  exact le_of_eq (by ring)
end ConvexOrthogonal.SPQR.Cuts
