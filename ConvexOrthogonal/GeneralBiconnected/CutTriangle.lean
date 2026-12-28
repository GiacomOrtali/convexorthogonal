import ConvexOrthogonal.GeneralBiconnected.CutSeries
import ConvexOrthogonal.GeneralBiconnected.CutParallel
import ConvexOrthogonal.SeriesParallel.SPRotations

/-! §§4.2–4.5. Input to the table algorithm from a binary refinement
of cycle nodes, parallel bundles, and leaves. The descriptions only
specify the incident directed edges and the order of their endpoints.
They make no reference to incidence lists or to tables. -/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {i : Wire D}

structure Triangle (D : Data N E V) (i : Wire D) (p : PairIn D i.1) : Prop where
  left : D.endAt i.1 i.2 = D.endAt p.x.1 p.x.2
  right : D.endAt i.1 (!i.2) = D.endAt p.y.1 (!p.y.2)
  middle : D.endAt p.x.1 (!p.x.2) = D.endAt p.y.1 p.y.2

private theorem cast_gate {L : Ports D} {a b u v : PoleSpec (Dart E)}
    (ea : u = a) (eb : v = b) (g : Gate D L d a b) (h : g.Wired) :
    ∃ k : Gate D L d u v, k.Wired := by
  subst u v
  exact ⟨g,h⟩

theorem series (c : Cuts D H) (p : PairIn D i.1) (k : D.kind i.1.src = .S)
    (a : Triangle D i p) :
    ∃ g : Gate D c.ports i.1 (c.ports i).1 (c.ports i).2, g.Wired := by
  have cover := p.split (by simp [k])
  have uv := c.endpoints i.1 i.2
  have ux := c.endpoints p.x.1 p.x.2
  have vy := c.endpoints p.y.1 p.y.2
  have un : D.endAt i.1 i.2 ≠ D.endAt p.y.1 p.y.2 := by rw [a.left,← a.middle]; exact ux
  have vn : D.endAt i.1 (!i.2) ≠ D.endAt p.x.1 (!p.x.2) := by
    rw [a.right,a.middle]; exact vy.symm
  have left := c.free_end (t:=p.y.2) p.cx p.cy cover a.left un (by rw [← a.right]; exact uv)
  have right := c.free_end (t:=p.x.2) p.cy p.cx (fun e => (cover e).trans or_comm)
    a.right (by rw [← a.left]; exact uv.symm) vn
  have first := c.middle (t:=i.2) p.cx p.cy p.ne cover a.middle
    (by rw [a.middle]; exact un.symm) vn.symm
  have second := c.middle (t:=i.2) p.cy p.cx p.ne.symm (fun e => (cover e).trans or_comm)
    a.middle.symm un.symm (by rw [← a.middle]; exact vn.symm)
  have separate := c.separate i
  change Region.Separate (c.spec i.1 i.2) (c.spec i.1 (!i.2)) at separate
  rw [left,right] at separate
  exact cast_gate left right (.series k p separate) ⟨first,second⟩

inductive Basic (D : Data N E V) (i : Wire D) : Prop where
  | leaf : D.kind i.1.src = .Q → Basic D i
  | series (p : PairIn D i.1) : D.kind i.1.src = .S → Triangle D i p → Basic D i
  | pair (p : PairIn D i.1) : D.kind i.1.src = .P →
      Aligned D i p.x → Aligned D i p.y → Basic D i
  | triple (p : TripleIn D i.1) : D.kind i.1.src = .P →
      Aligned D i p.x → Aligned D i p.y → Aligned D i p.z → Basic D i

theorem gate (c : Cuts D H) (h : Basic D i) :
    ∃ g : Gate D c.ports i.1 (c.ports i).1 (c.ports i).2, g.Wired := by
  cases h with
  | leaf k => exact ⟨c.leaf _ _ k,True.intro⟩
  | series p k a => exact c.series p k a
  | pair p k x y => exact ⟨_,c.both p k x y⟩
  | triple p k x y z => exact ⟨_,c.six p k x y z⟩

theorem layout (c : Cuts D H) (ne : Nonempty (Direction D.tree))
    (h : ∀ i, Basic D i) : ∃ (I : Instructions D c.ports) (ts : List (Trial D)), I.Layout H ts := by
  choose I hI using fun i => c.gate (h i)
  obtain ⟨ts,dt,roots⟩ := c.trials ne
  exact ⟨I,ts,c.all_named,hI,dt,roots⟩

end ConvexOrthogonal.SPQR.Cuts
