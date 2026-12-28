import ConvexOrthogonal.SeriesParallel.TwoPass

/-! §5.6. S, P and Q instructions above arbitrary subproblems.
The input messages may themselves come from rigid nodes. -/
namespace ConvexOrthogonal.SPQR
open Table Region
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E}

/-- Only incidence data. A side uses exactly the edges on its side of
the tree, follows the vertex rotation and has two distinct poles. -/
structure SideData (D : Data N E V) (d : Direction D.tree) (u v : PoleSpec (Dart E))
    (P : Region E) : Prop where
  separate : Separate u v
  edges : ∃ es, Owns D d es ∧ Tracks P es

def Gate.region (g : Gate D L d u v) (F : Wire D → Region E) : Region E := by
  cases g with
  | edge a _ _ _ => exact Q.region a
  | series _ p _ =>
    exact Region.series (F p.x) (F p.y) (L p.x).2 (L p.y).1
  | both _ p _ =>
    exact Region.both (F p.x) (F p.y)
      (L p.x).1 (L p.x).2 (L p.y).1 (L p.y).2 u v
  | six _ p _ =>
    exact Region.six (F p.x) (F p.y) (F p.z)
      (L p.x).1 (L p.x).2 (L p.y).1 (L p.y).2 (L p.z).1 (L p.z).2 u v

def DataFor (L : Ports D) (F : Wire D → Region E) (i : Wire D) :=
  SideData D i.1 (L i).1 (L i).2 (F i)

theorem Gate.side (g : Gate D L d u v) (ih : ∀ i : Wire D, d.Child i.1 → DataFor L F i) :
    SideData D d u v (g.region F) := by
  cases g with
  | edge a real h k =>
    refine ⟨Q.separate h k,[a.1],⟨by simp,?_⟩,Q.tracks a⟩
    intro e
    have he := d.edge
    rw [← real] at he ⊢
    rw [D.single_edge _ he,List.mem_singleton]
  | series k p sep | both k p sep =>
    obtain ⟨a,ha,ta⟩ := (ih p.x p.cx).edges
    obtain ⟨b,hb,tb⟩ := (ih p.y p.cy).edges
    refine ⟨sep,_,Owns.of_pair p (by rw [k]; decide) ha hb,?_⟩
    first | exact ta.series tb | exact ta.both tb
  | six k p sep =>
    obtain ⟨a,ha,ta⟩ := (ih p.x p.cx).edges
    obtain ⟨b,hb,tb⟩ := (ih p.y p.cy).edges
    obtain ⟨c,hc,tc⟩ := (ih p.z p.cz).edges
    exact ⟨sep,_,Owns.of_triple p (by rw [k]; decide) ha hb hc,ta.six tb tc⟩

variable [DecidableEq E]

theorem Gate.closed (g : Gate D L d u v)
    (ih : ∀ i : Wire D, d.Child i.1 → DataFor L F i)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j)
    (ok : ∀ i h, Closed (Item.table (F i).items) (Rows.read (sub i h))) :
    Closed (Item.table (g.region F).items) (Rows.read (g.step true sub)) := by
  cases g with
  | edge a _ hu hv =>
    simp only [region,step,Plan.finish,↓reduceIte,Q.table hu hv]
    exact Rows.closed (chain_closed (by rw [hu]; rfl) (by rw [hv]; rfl) 0)
  | series k p sep =>
    obtain ⟨_,ha,ta⟩ := (ih p.x p.cx).edges
    obtain ⟨_,hb,tb⟩ := (ih p.y p.cy).edges
    have nd := (Owns.of_pair p (by rw [k]; decide) ha hb).1
    simp only [region,step,Plan.finish,↓reduceIte]
    rw [← funext (Region.series_min ta tb nd (ih _ p.cx).separate (ih _ p.cy).separate)]
    exact Rows.closed (series_closed (ok _ p.cx) (ok _ p.cy))
  | both k p sep =>
    obtain ⟨_,ha,ta⟩ := (ih p.x p.cx).edges
    obtain ⟨_,hb,tb⟩ := (ih p.y p.cy).edges
    have nd := (Owns.of_pair p (by rw [k]; decide) ha hb).1
    simp only [region,step,Plan.finish,↓reduceIte]
    rw [← funext (Region.both_min (u:=u) (v:=v) ta tb nd (ih _ p.cx).separate (ih _ p.cy).separate)]
    exact Rows.closed (both_closed (ok _ p.cx) (ok _ p.cy))
  | six k p sep =>
    obtain ⟨_,ha,ta⟩ := (ih p.x p.cx).edges
    obtain ⟨_,hb,tb⟩ := (ih p.y p.cy).edges
    obtain ⟨_,hc,tc⟩ := (ih p.z p.cz).edges
    have nd := (Owns.of_triple p (by rw [k]; decide) ha hb hc).1
    simp only [region,step,Plan.finish,↓reduceIte]
    rw [← funext (Region.six_min (u:=u) (v:=v) ta tb tc nd
      (ih _ p.cx).separate (ih _ p.cy).separate (ih _ p.cz).separate)]
    exact Rows.closed (six_closed (ok _ p.cx) (ok _ p.cy) (ok _ p.cz))

end ConvexOrthogonal.SPQR
