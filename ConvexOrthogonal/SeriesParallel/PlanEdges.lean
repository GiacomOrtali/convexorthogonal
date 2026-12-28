import ConvexOrthogonal.SeriesParallel.Gates

/-! §4.5 le:all-tables. Even when the tree is unfolded independently
in each direction, edge ownership is exactly the cut in de:5. -/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {d : Direction D.tree} {u v : PoleSpec (Dart E)}

def Owns (D : Data N E V) (d : Direction D.tree) (es : List E) :=
  es.Nodup ∧ ∀ e, e ∈ es ↔ D.expansion d.src d.dst e

theorem Owns.disjoint {i j : Direction D.tree} {a b : List E}
    (x : Owns D i a) (y : Owns D j b) (hi : d.Child i) (hj : d.Child j) (ne : i ≠ j) :
    ∀ e ∈ a, ∀ f ∈ b, e ≠ f := by
  rintro e he _ hf rfl
  have ha := (x.2 _).mp he
  have hb := (y.2 _).mp hf
  obtain ⟨i,k,ik⟩ := i
  obtain ⟨j,l,jl⟩ := j
  have hk : k = d.src := hi.1
  have hl : l = d.src := hj.1
  subst k l
  obtain rfl := Tree.unique_child ik jl ha hb
  exact ne rfl

theorem Owns.of_pair (p : PairIn D d) (k : D.kind d.src ≠ .Q)
    {a b : List E} (x : Owns D p.x.1 a) (y : Owns D p.y.1 b) :
    Owns D d (a ++ b) := by
  refine ⟨List.nodup_append.mpr ⟨x.1,y.1,x.disjoint y p.cx p.cy p.ne⟩,?_⟩
  intro e
  rw [List.mem_append,x.2,y.2]
  constructor
  · rintro (h|h)
    · exact p.cx.subset h
    · exact p.cy.subset h
  · intro h
    obtain ⟨n,hn,ne,hc⟩ := (D.children d.edge k e).mp h
    let j : Direction D.tree := ⟨n,d.src,hn⟩
    have hj : D.expansion j.src j.dst e := hc
    rcases p.all j ⟨rfl,ne⟩ with eq | eq
    · exact .inl (eq ▸ hj)
    · exact .inr (eq ▸ hj)

theorem Owns.of_triple (p : TripleIn D d) (k : D.kind d.src ≠ .Q)
    {a b c : List E} (x : Owns D p.x.1 a) (y : Owns D p.y.1 b) (z : Owns D p.z.1 c) :
    Owns D d (a ++ b ++ c) := by
  have hxy := List.nodup_append.mpr ⟨x.1,y.1,x.disjoint y p.cx p.cy p.xy⟩
  refine ⟨List.nodup_append.mpr ⟨hxy,z.1,?_⟩,?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (x.disjoint z p.cx p.cz p.xz e)
      (y.disjoint z p.cy p.cz p.yz e)
  intro e
  rw [List.mem_append,List.mem_append,x.2,y.2,z.2]
  constructor
  · rintro ((h|h)|h)
    · exact p.cx.subset h
    · exact p.cy.subset h
    · exact p.cz.subset h
  · intro h
    obtain ⟨n,hn,ne,hc⟩ := (D.children d.edge k e).mp h
    let j : Direction D.tree := ⟨n,d.src,hn⟩
    have hj : D.expansion j.src j.dst e := hc
    rcases p.all j ⟨rfl,ne⟩ with eq | eq | eq
    · exact .inl (.inl (eq ▸ hj))
    · exact .inl (.inr (eq ▸ hj))
    · exact .inr (eq ▸ hj)

theorem Gate.owns (g : Gate D L d u v)
    (sub : (j : Wire D) → d.Child j.1 → Subplan L j)
    (ih : ∀ j h, Owns D j.1 (sub j h).edges) : Owns D d (g.tree sub).edges := by
  cases g with
  | edge a real hu hv =>
    refine ⟨by change [a.1].Nodup; simp,?_⟩
    intro e
    have h := d.edge
    change e ∈ [a.1] ↔ _
    rw [← real] at h ⊢
    rw [D.single_edge _ h,List.mem_singleton]
  | series k p sep | both k p sep =>
    exact Owns.of_pair p (by rw [k]; decide) (ih _ p.cx) (ih _ p.cy)
  | six k p sep =>
    exact Owns.of_triple p (by rw [k]; decide) (ih _ p.cx) (ih _ p.cy) (ih _ p.cz)

theorem Instructions.owns (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (i : Wire D) : Owns D i.1 (I.expand ns all i).edges := by
  rw [expand]
  apply Gate.owns
  intro j hj
  exact Instructions.owns I ns all j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

end ConvexOrthogonal.SPQR
