import ConvexOrthogonal.PlaneGraphs.RequestFor

/-!
# Local scans in the fixed-embedding reduction (§§3.4 and 6)

The accounting unit for local work is a visit to a record in the
input, in a subdivision list, in the intermediate networks or in the
output slots. An adjacency-list traversal charges one record per
vertex and two per arc. The parameter passes counts complete scans.
This is a cost model for the reduction, separate from the external
algorithm times and from evaluation of the mathematical Lean proofs.
-/
namespace ConvexOrthogonal.Plane
open External
variable {E : Type} {G : Plane E}

theorem vertices_positive (part : G.Partitions) (hne : G.outer ≠ []) :
    0 < G.vertices.length := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hm := part.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨G.outer,List.mem_cons_self,hd⟩)
  obtain ⟨v,hv,_⟩ := List.mem_flatten.mp (part.vertices.mem_iff.mpr hm)
  exact List.length_pos_of_mem hv

variable [DecidableEq E]

/-- A scan includes both input dart partitions, the lists of G*, the
unaugmented padded arcs, the solver graph, the circulation graph,
and storage for the bend list of every edge. The solver graph already
has two arcs per augmented arc. -/
def records (G : Plane E) (P : Request) : ℕ :=
  G.vertices.length + G.edges.length + G.faces.length + 2*(darts G.edges).length +
  G.subdivision.nodes + 2*G.subdivision.corners + Fintype.card G.ArcIx +
  P.n + 3*P.m + P.closed.n + 2*P.closed.m + G.subdivision.virtual.length

def work (G : Plane E) (P : Request) (passes : ℕ) := passes * G.records P

theorem scan_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (P : Request) (size : P.Size G.vertices.length) :
    G.records P ≤ 8192*G.vertices.length := by
  have he := part.max_edges deg
  have hv := G.virtual_count
  have hn := (network_size part deg euler).1
  have hf : G.faces.length = G.inner.length + 1 := by simp [faces]
  obtain ⟨pos,nodes,arcs⟩ := size
  rw [records,darts_length, G.arc_numbers.1, Request.closed_n,Request.closed_m,
    corner_count part]
  omega

theorem work_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (P : Request) (size : P.Size G.vertices.length) (passes : ℕ) :
    G.work P passes ≤ (passes*8192) * G.vertices.length := by
  rw [work,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (scan_bound part deg euler P size)

end ConvexOrthogonal.Plane
