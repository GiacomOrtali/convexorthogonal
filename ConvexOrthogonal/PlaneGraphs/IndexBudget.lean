import ConvexOrthogonal.PlaneGraphs.IndexTraffic
import ConvexOrthogonal.PlaneGraphs.IndexNumbers

/-!
§§3.2 and 6. Record visits for the original graph and its expansion.
The two input partitions, the marked edges, virtual pairs and expanded
face streams are counted separately. The table bound then applies to
the cached subdivision used in `scanIndex`.
-/
namespace ConvexOrthogonal.Plane
open Indexing
variable {E : Type} {G : Plane E}

/-- Compute the flags (filter, map, initialize, scatter), expand both
partitions and generate virtual degree-two rows. Allow a reversal,
map and concatenation for every ordered list of virtual positions. -/
def expansionWork (a : G.Numbers) : ℕ :=
  let H := cached a
  let marking := G.edges.length + 3*G.outer.length + 3*(marks a).length
  let pairs := 3*G.edges.length + 6*H.virtual.length
  let vertices := 4*G.vertices.length + 2*G.vertices.flatten.length + 4*H.virtual.length
  let faces := 4*G.faces.length + 4*(G.outer :: G.inner).flatten.length +
    10*(H.faces.flatMap Prod.snd).length
  marking + pairs + vertices + faces

variable [DecidableEq E]

def scanWork (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers) : ℕ :=
  let H := cached a
  have eq : H = G.subdivision := cached_eq part a
  let b : Address H.vertices.flatten (12 * G.edges.length) :=
    eq.symm ▸ BlockID.numbering part a
  expansionWork a + H.tableWork b (by rw [eq]; exact corners_positive part hne)

theorem expansion_work (a : G.Numbers) (part : G.Partitions)
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    expansionWork a ≤ 512*G.vertices.length + 8 := by
  have em := part.max_edges deg
  have vm := G.virtual_count
  have cf := corner_count part
  have mark : (marks a).length ≤ G.outer.length := by
    rw [marks,List.length_map]
    exact List.length_filter_le _ _
  have wf := part.walks.length_eq
  rw [darts_length,List.flatten_cons,List.length_append] at wf
  have ff : G.faces.length = G.inner.length + 1 := by simp [faces]
  unfold expansionWork
  dsimp only
  rw [cached_eq part a,part.vertices.length_eq,part.walks.length_eq,darts_length,
    part.subwalk_perm.length_eq]
  unfold Layout.corners at cf
  omega

theorem scan_work (a : G.Numbers) (part : G.Partitions) (hne : G.outer ≠ [])
    (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    scanWork part hne a ≤ 2456*G.vertices.length := by
  let H := cached a
  have eq : H = G.subdivision := cached_eq part a
  let b : Address H.vertices.flatten (12 * G.edges.length) :=
    eq.symm ▸ BlockID.numbering part a
  have pc : 0 < H.corners := by rw [eq]; exact corners_positive part hne
  have hp := H.table_work b pc (by rw [eq]; exact part.subwalk_perm)
  have ex := expansion_work a part deg euler
  have em := part.max_edges deg
  have hn : H.nodes ≤ 37 * G.vertices.length + 2 := by
    rw [eq]
    exact (network_size part deg euler).1
  have he := part.edges_positive hne
  change expansionWork a + H.tableWork b pc ≤ _
  omega

end ConvexOrthogonal.Plane
