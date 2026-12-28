import ConvexOrthogonal.SeriesParallel.CompactEmission
import ConvexOrthogonal.SeriesParallel.CompactTotal

/-!
§4.5 le:all-tables, co:closure and th:28. Output in the form of
a rotation system with preceding vertex angles, one oriented bend
word per edge and one dart identifying the outer face. The output
is generated directly by the accumulator traversal. Its correctness
does not require materializing any expanded plane in the algorithm.
The theorem charges the DP scans, the scans to recover choices and
the emission. It assumes numbered normalized SPQR data and the
external order theorem. It does not charge tree preprocessing or
conversion of this combinatorial representation to grid coordinates.
-/
namespace ConvexOrthogonal
open Plane Plane.Removal Table Recover Recover.Compact
variable {E : Type} {H : Plane E}

def Recover.Compact.Drawing.size (x : Drawing E) :=
  1 + x.data.words.length + x.data.rows.length +
  (x.data.words.map (fun p => p.2.length)).sum +
  (x.data.rows.map Prod.fst).flatten.length + (x.data.rows.map (fun r => r.2.length)).sum

def Recover.Compact.Drawing.Optimal (x : Drawing E) (H : Plane E) :=
  ∃ G, Embeds H G ∧ ∃ z, G.Convex z ∧ x.data.Represents x.root G z ∧
    ∀ K, Embeds H K → ∀ y, K.Convex y → G.cost z ≤ K.cost y

namespace SPQR.Instructions

namespace CompactResult

def drawing : CompactResult H → Option (Drawing E)
  | .impossible _ => none
  | .optimal _ c _ => some c.draw

def emission : CompactResult H → Nat
  | .impossible _ => 0
  | .optimal _ c _ => c.emission

theorem emission_le (r : CompactResult H) : r.emission ≤ 49*r.visits := by
  cases r with
  | impossible _ => exact Nat.zero_le _
  | optimal _ c _ => exact c.emission_le

variable [DecidableEq E]

theorem drawing_none (r : CompactResult H) :
    r.drawing = none ↔ ¬∃ G, Embeds H G ∧ ∃ z, G.Convex z := by
  cases r with
  | impossible h => exact ⟨fun _ => h,fun _ => rfl⟩
  | optimal n c _ =>
    obtain ⟨a,_⟩ := c.realizes
    exact ⟨by simp [drawing],fun h => False.elim (h ⟨_,a.embeds,_,a.convex⟩)⟩

theorem drawing_some (r : CompactResult H) (x : Drawing E) (hx : r.drawing = some x)
    (prices : ∀ n, r.value = some n → n ≤ 7*H.edges.length)
    (edges : H.edges.length ≤ 2*H.vertices.length) :
    x.Optimal H ∧ x.size ≤ 2+26*H.vertices.length ∧
      (∀ a ∈ x.data.words, a.2.length ≤ 7) ∧ x.data.words.length = H.edges.length := by
  cases r with
  | impossible => contradiction
  | optimal n c least =>
    obtain rfl := Option.some.inj hx
    obtain ⟨S,h⟩ := c.realizes
    have eq := S.embeds.edges.length_eq
    refine ⟨⟨_,S.embeds,_,S.convex,h,fun K e y hy => by rw [S.cost]; exact least K e y hy⟩,
      ?_,c.bounded_words,h.words_count.trans eq⟩
    rw [Drawing.size,h.words_count,h.rotation_count,h.bends,h.darts_count S.embeds.part,
      h.ticks_count S.embeds.part,S.cost]
    have := prices n rfl
    have := S.embeds.euler
    omega

end CompactResult

variable {N V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]
    {ns : List N} {ts : List (Trial D)} {I : Instructions D L}

def drawFactor := compactFactor + 49*4

theorem compact_drawing (all : ∀ i, i ∈ ns) (b : NodeIndex D.tree ns.length)
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    let out := I.compact ns all b ts input lay ext
    (out.drawing = none ↔ ¬∃ G, Embeds H G ∧ ∃ z, G.Convex z) ∧
    (∀ x, out.drawing = some x →
      x.Optimal H ∧ x.size ≤ 2+26*H.vertices.length ∧
      (∀ a ∈ x.data.words, a.2.length ≤ 7) ∧ x.data.words.length = H.edges.length) ∧
    I.dfsWork b false ts + I.second b ts out.value + out.debit + out.emission ≤
      drawFactor * H.vertices.length := by
  let out := I.compact ns all b ts input lay ext
  obtain ⟨opt,_,work,visits,_⟩ := compact_scans all b input lay ext nn deg
  refine ⟨out.drawing_none,fun x h => out.drawing_some x h ?_ (input.part.max_edges deg),?_⟩
  · intro n hn
    have eq : I.dfsSolve b false ts = some n :=
      (dfs_cost input lay ext b false).trans (opt.symm.trans hn)
    exact (dfs_prices input deg I b false ts all n eq).1
  · rw [drawFactor,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add work (Nat.le_trans out.emission_le (Nat.mul_le_mul_left _ visits))

end SPQR.Instructions
end ConvexOrthogonal
