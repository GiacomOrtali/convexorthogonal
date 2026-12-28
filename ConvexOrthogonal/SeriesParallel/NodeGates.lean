import ConvexOrthogonal.SeriesParallel.NodeChoices

/-!
§4.5 le:all-tables, th:28. Decode a successful local test into an
instruction. In the series case the equalities of the two outer
ports come from the cut identity, so the cast requires no data.
The parameter L is a runtime lookup of the computed port array.
-/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {L : Ports D} {i : Wire D} {t : Traversal D.tree}

namespace Candidate

def Two.input {x y : Wire D} (h : Two t i x y) : PairIn D i.1 :=
  ⟨x,y,(t.exact_children _ _).mp h.1,(t.exact_children _ _).mp h.2.1,h.2.2.1,
    fun d hd => h.2.2.2 d ((t.exact_children _ _).mpr hd)⟩

def Three.input {x y z : Wire D} (h : Three t i x y z) : TripleIn D i.1 :=
  ⟨x,y,z,(t.exact_children _ _).mp h.1,(t.exact_children _ _).mp h.2.1,
    (t.exact_children _ _).mp h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    fun d hd => h.2.2.2.2.2.2 d ((t.exact_children _ _).mpr hd)⟩

private theorem junction (c : Cuts D H) (eq : L = c.ports) (p : PairIn D i.1)
    (k : D.kind i.1.src = .S) (a : Triangle D i p) :
    (L i).1 = (L p.x).1 ∧ (L i).2 = (L p.y).2 ∧ (L p.x).2.Junction (L p.y).1 := by
  subst L
  have cover := p.split (by simp [k])
  have uv := c.endpoints i.1 i.2
  have un : D.endAt i.1 i.2 ≠ D.endAt p.y.1 p.y.2 := by
    rw [a.left,← a.middle]
    exact c.endpoints _ _
  have vn : D.endAt i.1 (!i.2) ≠ D.endAt p.x.1 (!p.x.2) := by
    rw [a.right,a.middle]
    exact (c.endpoints _ _).symm
  exact ⟨c.free_end (t:=p.y.2) p.cx p.cy cover a.left un (by rw [← a.right]; exact uv),
    c.free_end (t:=p.x.2) p.cy p.cx (fun e => (cover e).trans or_comm)
      a.right (by rw [← a.left]; exact uv.symm) vn,
    c.middle (t:=i.2) p.cx p.cy p.ne cover a.middle (by rw [a.middle]; exact un.symm) vn.symm,
    c.middle (t:=i.2) p.cy p.cx p.ne.symm (fun e => (cover e).trans or_comm)
      a.middle.symm un.symm (by rw [← a.middle]; exact vn.symm)⟩

private def transport {a b u v : PoleSpec (Dart E)} {d : Direction D.tree}
    (hu : u = a) (hv : v = b) (g : Gate D L d a b) (hw : g.Wired) :
    {z : Gate D L d u v // z.Wired} := by
  subst u v
  exact ⟨g,hw⟩

def decode (c : Cuts D H) (eq : L = c.ports) (t : Traversal D.tree) (i : Wire D)
    (g : Candidate D) (h : Pass t i g) :
    {z : Gate D L i.1 (L i).1 (L i).2 // z.Wired} := by
  have sep : Region.Separate (L i).1 (L i).2 := by rw [eq]; exact c.separate i
  cases g with
  | leaf =>
    have k : D.kind i.1.src = .Q := h
    refine ⟨.edge (D.real _ k,i.2) (D.inverse _ k) ?_ ?_,True.intro⟩
    · rw [eq]
      exact c.real _ (D.inverse _ k)
    · rw [eq]
      exact c.real _ (D.inverse _ k)
  | series x y =>
    obtain ⟨k,xy,a,b,d⟩ := h
    have j := junction c eq (i:=i) xy.input k ⟨a,b,d⟩
    exact transport j.1 j.2.1 (.series k xy.input (by rw [← j.1,← j.2.1]; exact sep)) j.2.2
  | pair x y =>
    obtain ⟨k,xy,a,b⟩ := h
    refine ⟨.both k xy.input sep,?_⟩
    subst L
    exact c.both (i:=i) xy.input k a b
  | triple x y z =>
    obtain ⟨k,xyz,a,b,d⟩ := h
    refine ⟨.six k xyz.input sep,?_⟩
    subst L
    exact c.six (i:=i) xyz.input k a b d

end Candidate

variable [DecidableEq (Direction D.tree)] [DecidableEq V]
    (c : Cuts D H) (eq : L = c.ports) (t : Traversal D.tree) (basic : ∀ i, Basic D i)

def build (c : Cuts D H) (eq : L = c.ports) (t : Traversal D.tree)
    (basic : ∀ i, Basic D i) : Instructions D L :=
  fun i =>
    let g := Candidate.pick t i (basic i)
    (Candidate.decode c eq t i g.val g.property.2).val

theorem build_layout {n : Nat} (b : NodeIndex D.tree n) :
    (build c eq t basic).Layout H (roots D b H.edges) := by
  obtain ⟨dart,atH⟩ := roots_spec b c
  refine ⟨?_,?_,dart,?_⟩
  · rw [eq]
    exact c.all_named
  · intro j
    let g := Candidate.pick t j (basic j)
    exact (Candidate.decode c eq t j g.val g.property.2).property
  · rw [eq]
    exact atH

end ConvexOrthogonal.SPQR.Cuts
