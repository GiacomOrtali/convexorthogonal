import ConvexOrthogonal.SeriesParallel.Select
import ConvexOrthogonal.SeriesParallel.Plan

/-! §4.5. Recover actual marked planes, including all sector sizes
and bend words, from finite Q, S and ordered P₂ entries. -/
namespace ConvexOrthogonal.Recover
open Table Region Join Plane.Removal
variable {E : Type} {u v w w' ua va ub vb : PoleSpec (Dart E)}
  {P Q : Region E} {a b : List E} {i j n : Nat} {s : State u v}

structure Built (P : Region E) (s : State u v) (n : Nat) where
  G : Plane E
  p : PartialShape G
  member : P G p.left p.right
  state : p.HasState s
  cost : G.cost p.shape = n

abbrev ReadBack (P : Region E) (A : State u v → Cost) :=
  ∀ s n, A s = some n → Built P s n

def edge (d : Dart E) (hu : u.inside = [d]) (hv : v.inside = [d.twin])
    (s : State u v) (n : Nat) (h : Chain.entry 4 0 s = some n) : Built (ConvexOrthogonal.Q.region d) s n := by
  let w := pick (Chain.words 7) (fun w => Chain.Accepts 4 s w ∧ w.length = n) (by
    obtain ⟨w,ok,l,e⟩ := Chain.mem_costs.mp (List.min?_eq_some_iff.mp h).1
    exact ⟨w,(Chain.mem_words ..).mpr l,ok,e⟩)
  let p := ConvexOrthogonal.Q.build d w.val w.property.2.1
  refine ⟨_,p,⟨rfl,rfl,rfl⟩,ConvexOrthogonal.Q.state hu hv w.property.2.1,?_⟩
  have eq : p.L = w.val := by
    rcases d with ⟨_,b⟩
    cases b
    · exact (List.append_nil _).trans (bar_bar _)
    · exact List.append_nil _
  rw [(ConvexOrthogonal.Q.expose (d:=d) (p:=p) ⟨rfl,rfl,rfl⟩).2,eq,w.property.2.2]

def turnsFor (f : Turn → Turn → Prop) [∀ x y, Decidable (f x y)] (h : ∃ x y, f x y) :
    {z : Turn × Turn // f z.1 z.2} :=
  let z := pick (turns.flatMap fun x => turns.map (x,·)) (fun z => f z.1 z.2) (by
    obtain ⟨x,y,h⟩ := h
    exact ⟨(x,y),List.mem_flatMap.mpr ⟨x,mem_turns _,List.mem_map.mpr ⟨y,mem_turns _,rfl⟩⟩,h⟩)
  ⟨z.val,z.property.2⟩

local instance (t : PathType) (w : Word) : Decidable (Admissible t w) :=
  decidable_of_iff _ (Chain.bounded_four _ _)

local instance (t : PathType) (w : Word) : Decidable (Join.Closed t w) := by
  unfold Join.Closed CyclicNoPair
  infer_instance

variable [DecidableEq E]

local instance (a : PortRecord u) (b : PortRecord v) (l r : Turn) :
    Decidable (a.Junction b l r) := by
  unfold PortRecord.Junction
  infer_instance

/-- Edge lists here certify disjointness and rotation consistency.
They are proof data, so backtracking need not build lists of all
descendant edges just to describe a recursive call. -/
def Two (P Q : Region E) := ∃ a b, Tracks P a ∧ Tracks Q b ∧ (a ++ b).Nodup

def Three (P Q R : Region E) :=
  ∃ a b c, Tracks P a ∧ Tracks Q b ∧ Tracks R c ∧ (a ++ b ++ c).Nodup

omit [DecidableEq E] in
theorem Two.swap (t : Two P Q) : Two Q P := by
  obtain ⟨a,b,x,y,h⟩ := t
  exact ⟨b,a,y,x,List.perm_append_comm.nodup h⟩

omit [DecidableEq E] in
theorem Three.head {R : Region E} (t : Three P Q R) : Three Q P R := by
  obtain ⟨a,b,c,x,y,z,h⟩ := t
  exact ⟨b,a,c,y,x,z,(List.perm_append_comm.append_right _).nodup h⟩

omit [DecidableEq E] in
theorem Three.tail {R : Region E} (t : Three P Q R) : Three P R Q := by
  obtain ⟨a,b,c,x,y,z,h⟩ := t
  refine ⟨a,c,b,x,z,y,?_⟩
  rw [List.append_assoc] at h ⊢
  exact (List.perm_append_comm.append_left _).nodup h

def glueS {x : State u w} {y : State w' v} (tracks : Two P Q) (dx : Separate u w) (dy : Separate w' v)
    (X : Built P x i) (Y : Built Q y j) (ok : Series.Accepted x y s) (eq : i+j=n) :
    Built (Region.series P Q w w') s n := by
  have hx := X.state
  have hy := Y.state
  let z := turnsFor _ ((Series.accepted_iff hx hy).mp ok)
  obtain ⟨hj,hk,hs,hu,hv,hl,hr,sl,sr⟩ := z.property
  have du := (outside hx dx).2
  have dv := (outside hy dy).1
  have facts : (X.G.edges ++ Y.G.edges).Nodup ∧ X.G.FollowsRotation ∧ Y.G.FollowsRotation := by
    obtain ⟨_,_,hp,hq,nd⟩ := tracks
    obtain ⟨eg,rg⟩ := hp _ _ _ X.member
    obtain ⟨eh,rh⟩ := hq _ _ _ Y.member
    exact ⟨(eg.append eh).symm.nodup nd,rg,rh⟩
  obtain ⟨dis,rg,rh⟩ := facts
  let g : Series.Gluing X.p Y.p x.portV y.portU z.val.1 z.val.2 :=
    ⟨piece X.p _ _ hx.2.2.2.2 (.inl rfl),piece Y.p _ _ hy.2.2.2.1 (.inr rfl),
     hj,dis,hk⟩
  exact ⟨g.graph,g.combined hl hr,⟨X.G,Y.G,g.toCut du dv,X.member,Y.member,
    g.covers du dv,(g.graph_eq du dv).symm,g.follows rg rh,rfl,rfl⟩,
    g.state hx.2.2.2.1 hy.2.2.2.2 du dv hl hr hs hu hv sl sr,
    g.cost.trans (by rw [X.cost,Y.cost,eq])⟩

def glueP {x : State ua va} {y : State ub vb} (tracks : Two P Q) (dx : Separate ua va) (dy : Separate ub vb)
    (X : Built P x i) (Y : Built Q y j) (ok : Parallel.Accepted x y s) (eq : i+j=n) :
    Built (Region.parallel P Q ua va ub vb u v) s n := by
  have hx := X.state
  have hy := Y.state
  let z := turnsFor _ ((Parallel.accepted_iff hx hy).mp ok)
  obtain ⟨hu,hv,hl,_,_,hr,sl,sr,hf⟩ := z.property
  have facts : (X.G.edges ++ Y.G.edges).Nodup ∧ X.G.FollowsRotation ∧ Y.G.FollowsRotation := by
    obtain ⟨_,_,hp,hq,nd⟩ := tracks
    obtain ⟨eg,rg⟩ := hp _ _ _ X.member
    obtain ⟨eh,rh⟩ := hq _ _ _ Y.member
    exact ⟨(eg.append eh).symm.nodup nd,rg,rh⟩
  obtain ⟨dis,rg,rh⟩ := facts
  let g : Parallel.Gluing X.p Y.p x y s z.val.1 z.val.2 :=
    ⟨child X.p _ _ hx.2.2.2.1 hx.2.2.2.2 (outside hx dx).1,
     child Y.p _ _ hy.2.2.2.1 hy.2.2.2.2 (outside hy dy).1,
     hu,hv,dis⟩
  exact ⟨g.graph,g.combined hl hr hf,⟨X.G,Y.G,g.toCut,X.member,Y.member,
    g.covers,g.graph_eq.symm,g.follows rg rh,rfl,rfl⟩,g.state hl hr hf sl sr,
    g.cost.trans (by rw [X.cost,Y.cost,eq])⟩

end ConvexOrthogonal.Recover
