import ConvexOrthogonal.SeriesParallel.ClosureScan

/-! §4.5 co:closure and §5.6. For a fixed rotation system, the table
lookup for the complementary side minimizes over all compatible partial
representations. In dominance mode the requested words need only be
individually realizable. They need not occur in the same representation. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table
variable {E : Type} {G : Plane E} {d : Dart E} (r : Removal G d)

noncomputable def edgeTable (d : Dart E) : Key → Cost :=
  exactCost (fun w k => (types .OI).Valid (edgeWords d w) ∧ key (edgeWords d w) = k) List.length

/-- An exact lookup compares summaries by equality via the selected key.
The three-cap restriction in dominance mode applies to the query. -/
def Request (relaxed : Bool) (x y : Sides) : Prop :=
  if relaxed then (types .IO).Better x y ∧ (types .IO).Three y
  else x = y

noncomputable def complementTable (relaxed : Bool) (a : Split) : Key → Cost :=
  exactCost (fun p k => r.Compatible a p ∧
    ∃ y, Request relaxed (r.otherSides p.shape) y ∧ key y = k)
    (fun p => r.graph.cost p.shape)

noncomputable def closing (relaxed : Bool) :=
  scan (edgeTable d) (r.complementTable relaxed)

private theorem edge_key (d : Dart E) (w : Word) (h : (types .OI).Valid (edgeWords d w)) :
    key (edgeWords d w) ∈ keys := by
  have bound := outer_bounds _ h.1.1 (h.1.2 rfl)
  have he : rot (edgeWords d w).R = -rot (edgeWords d w).L := by
    obtain ⟨e,b⟩ := d
    cases b <;> simp [edgeWords,edgeSides,Dart.twin,Shape.turns,rot_bar]
  apply mem_keys <;> omega

variable {a : Split} {p : PartialShape r.graph}

theorem complement_valid (hp : r.Compatible a p) :
    (types .IO).Valid (r.otherSides p.shape) := by
  have hl := p.left_ok
  have hr := p.right_ok
  rw [hp.1,hp.2.2.1] at hl
  rw [hp.2.1,hp.2.2.1] at hr
  exact ⟨hl,hr⟩

theorem complement_key (hp : r.Compatible a p) : key (r.otherSides p.shape) ∈ keys := by
  have hl := p.le_20.1
  have hr := p.le_20.2.1
  unfold PartialShape.L at hl
  unfold PartialShape.R at hr
  rw [hp.1] at hl
  rw [hp.2.1] at hr
  exact mem_keys hl hr

theorem request_better {x y : Sides} {relaxed : Bool} (h : Request relaxed x y)
    (hx : (types .IO).Valid x) : (types .IO).Better x y := by
  cases relaxed
  · have he : x = y := h
    exact he ▸ Types.refl hx
  · exact h.1

variable [DecidableEq E]

theorem closing_sound (h : G.Partitions) {relaxed : Bool} {b : Nat}
    (hb : Below (r.closing relaxed) b) : ∃ s, G.Convex s ∧ G.cost s ≤ b := by
  obtain ⟨a,x,y,i,j,_,_,ht,hx,hy,le⟩ := scan_iff.mp hb
  obtain ⟨_,⟨w,⟨vw,rfl⟩,rfl⟩,li⟩ := minimum_below.mp hx
  obtain ⟨_,⟨p,⟨hp,q,req,rfl⟩,rfl⟩,lj⟩ := minimum_below.mp hy
  have better := request_better req (r.complement_valid hp)
  have vq : (types .IO).Valid q := ⟨better.1.2.1,better.2.2.1⟩
  have ok := (test_iff a vw vq).mp ht
  have z := Types.refl vw
  have ha : r.Accepted a w p :=
    ⟨hp,closure_improves z.1 z.2 better.1 better.2 ok⟩
  obtain ⟨hs,he⟩ := r.insert_valid h ha
  exact ⟨_,hs,by rw [he]; exact Nat.le_trans (Nat.add_le_add li lj) le⟩

theorem closing_complete (h : G.Partitions)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    {s : Shape E} (hc : G.Convex s) (relaxed : Bool)
    (hcaps : relaxed = true → caps (r.R.word s) ≤ 3) :
    Below (r.closing relaxed) (G.cost s) := by
  let a := r.splitAt s
  let w := s.bends d.1
  let p := r.restrict h hc euler
  have hp : r.Accepted a w p := r.read_back h hc euler
  have vw : (types .OI).Valid (edgeWords d w) := r.edge_admissible (s := s) hc
  have vp := r.complement_valid hp.1
  have req : Request relaxed (r.otherSides p.shape) (r.otherSides p.shape) := by
    cases relaxed
    · rfl
    · exact ⟨Types.refl vp,by simp [types,PairType.left],fun _ => hcaps rfl⟩
  apply scan_iff.mpr
  refine ⟨a,_,_,w.length,r.graph.cost p.shape,edge_key _ _ vw,r.complement_key hp.1,
    (test_iff a vw vp).mpr hp.2,?_,?_,Nat.le_of_eq (r.cost s).symm⟩
  · exact minimum_below.mpr ⟨_,⟨w,⟨vw,rfl⟩,rfl⟩,Nat.le_refl _⟩
  · exact minimum_below.mpr ⟨_,⟨p,⟨hp.1,_,req,rfl⟩,rfl⟩,Nat.le_refl _⟩

noncomputable def optimum (G : Plane E) : Cost :=
  minimum fun n => ∃ s, G.Convex s ∧ G.cost s = n

/-- Exact summaries suffice for a fixed choice of the outside edge. -/
theorem co_closure (h : G.Partitions)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    r.closing false = optimum G := by
  apply Table.ext
  intro b
  rw [optimum,minimum_below]
  constructor
  · intro hb
    obtain ⟨s,hc,le⟩ := r.closing_sound h hb
    exact ⟨_,⟨s,hc,rfl⟩,le⟩
  · rintro ⟨_,⟨s,hc,rfl⟩,le⟩
    obtain ⟨k,he,lk⟩ := r.closing_complete h euler hc false (by simp)
    exact ⟨k,he,Nat.le_trans lk le⟩

/-- The selected root may depend on the optimum. Only the complement
uses the restricted dominance table. -/
noncomputable def allRoots (G : Plane E) : Cost :=
  minimum fun n => ∃ d ∈ G.outer, ∃ r : Removal G d, r.closing true = some n

theorem dominance_closure (h : G.Partitions) (hf : G.FollowsRotation)
    (hn : G.Loopless) (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    allRoots G = optimum G := by
  apply Table.ext
  intro b
  rw [allRoots,optimum,minimum_below,minimum_below]
  constructor
  · rintro ⟨k,⟨d,hd,r,hk⟩,le⟩
    obtain ⟨s,hc,ls⟩ := r.closing_sound h (relaxed := true) ⟨k,hk,le⟩
    exact ⟨_,⟨s,hc,rfl⟩,ls⟩
  · rintro ⟨_,⟨s,hc,rfl⟩,le⟩
    obtain ⟨d,hd,r,_,_,cap,_⟩ := three_cap_restriction h hf hn degree orient hc euler
    obtain ⟨k,hk,lk⟩ := r.closing_complete h euler hc true (fun _ => cap)
    exact ⟨k,⟨d,hd,r,hk⟩,Nat.le_trans lk le⟩

end ConvexOrthogonal.Plane.Removal
