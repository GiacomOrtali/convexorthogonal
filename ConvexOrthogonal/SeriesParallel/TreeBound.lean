import ConvexOrthogonal.SeriesParallel.SPCorrect
import ConvexOrthogonal.PlaneGraphs.Size

/-! §4.5 le:all-tables. Linear size of the normalized S/P/Q tree,
derived directly from leaf ownership and local arities. -/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {d : Direction D.tree} {u v : PoleSpec (Dart E)}

def Spans {T : Tree N} (d : Direction T) (m : Nat) :=
  ∃ l : List N, l.length + 1 ≤ 2*m ∧ ∀ n, d.contains n → n ∈ l

private theorem next {T : Tree N} {i : Direction T} {n : N} (h : i.contains n)
    (ne : n ≠ i.src) : ∃ c, i.Child c ∧ c.contains n := by
  obtain ⟨x,hx,c⟩ := (Tree.branches (T := T) (a := i.src) n).resolve_left ne
  exact ⟨⟨x,i.src,hx⟩,⟨rfl,fun e => Tree.disjoint i.edge h (e ▸ c)⟩,c⟩

private theorem leaf {e : E} (eq : D.q e = d.src) : Spans d 1 := by
  refine ⟨[d.src],Nat.le_refl _,?_⟩
  intro n hn
  by_cases ne : n = d.src
  · simp [ne]
  obtain ⟨c,⟨eq',other⟩,_⟩ := next hn ne
  exact (other (D.leaf e _ _ (by rw [eq,← eq']; exact D.tree.symm c.edge)
    (by rw [eq]; exact d.edge))).elim

private theorem pair (p : PairIn D d) {a b : Nat} (hx : Spans p.x.1 a) (hy : Spans p.y.1 b) :
    Spans d (a+b) := by
  obtain ⟨s,hs,x⟩ := hx
  obtain ⟨t,ht,y⟩ := hy
  refine ⟨d.src :: (s ++ t),by rw [List.length_cons,List.length_append]; omega,?_⟩
  intro n hn
  rw [List.mem_cons,List.mem_append]
  by_cases ne : n = d.src
  · exact .inl ne
  obtain ⟨c,hc,m⟩ := next hn ne
  rcases p.all _ hc with rfl|rfl
  · exact .inr (.inl (x _ m))
  · exact .inr (.inr (y _ m))

private theorem triple (p : TripleIn D d) {a b e : Nat}
    (hx : Spans p.x.1 a) (hy : Spans p.y.1 b) (hz : Spans p.z.1 e) :
    Spans d (a+b+e) := by
  obtain ⟨s,hs,x⟩ := hx
  obtain ⟨t,ht,y⟩ := hy
  obtain ⟨l,hl,z⟩ := hz
  refine ⟨d.src :: (s ++ (t ++ l)),by simp only [List.length_cons,List.length_append]; omega,?_⟩
  intro n hn
  rw [List.mem_cons,List.mem_append,List.mem_append]
  by_cases ne : n = d.src
  · exact .inl ne
  obtain ⟨c,hc,m⟩ := next hn ne
  rcases p.all _ hc with rfl|rfl|rfl
  · exact .inr (.inl (x _ m))
  · exact .inr (.inr (.inl (y _ m)))
  · exact .inr (.inr (.inr (z _ m)))

theorem Gate.spans (g : Gate D L d u v)
    (sub : (j : Wire D) → d.Child j.1 → Subplan L j)
    (ih : ∀ j h, Spans j.1 (sub j h).edges.length) : Spans d (g.tree sub).edges.length := by
  cases g with
  | edge _ eq _ _ => exact leaf eq
  | series _ p _ | both _ p _ =>
    simp only [tree,Plan.edges,List.length_append]
    exact pair p (ih _ p.cx) (ih _ p.cy)
  | six _ p _ =>
    simp only [tree,Plan.edges,List.length_append]
    exact triple p (ih _ p.cx) (ih _ p.cy) (ih _ p.cz)

namespace Instructions
variable (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)

theorem spans (i : Wire D) : Spans i.1 (I.expand ns all i).edges.length := by
  rw [expand]
  apply Gate.spans
  intro j hj
  exact Instructions.spans j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

variable {H : Plane E}
include I all

theorem node_bound (t : Trial D) (h : H.Input) (nd : ns.Nodup) :
    ns.length + 2 ≤ 2 * H.edges.length := by
  obtain ⟨l,hl,sub⟩ := I.spans ns all t.wire
  have lab := (I.real_edge_perm ns all h t).length_eq
  rw [List.length_cons] at lab
  obtain ⟨s,hs,down⟩ := leaf (d := t.wire.1.flip) (e := t.dart.1) t.destination.symm
  have subset : ns ⊆ l ++ s := by
    intro x _
    by_cases hx : t.wire.1.contains x
    · exact List.mem_append_left _ (sub x hx)
    · exact List.mem_append_right _ (down _ (flip_side.mpr hx))
  have := nd.length_le_of_subset subset
  rw [List.length_append] at this
  omega

theorem linear_writes (t : Trial D) (h : H.Input) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (nn : ns.Nodup) (ds : List (Direction D.tree)) (nd : ds.Nodup) :
    ds.length + 6 ≤ 8 * H.vertices.length := by
  have := I.node_bound ns all t h nn
  have := h.part.max_edges deg
  have := Direction.number_of_writes t.wire.1.src ns all ds nd
  omega

end Instructions
end ConvexOrthogonal.SPQR
