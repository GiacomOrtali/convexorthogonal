import ConvexOrthogonal.GeneralBiconnected.OracleInterface

/-! §5.3, le:compatible-R-oracle. Restore one genuine child for each
component of a row decomposition. The hypotheses on the parent are the
ordinary sector and cycle checks and the bounded open words, without any
assumption that they already satisfy a dominance query. -/

namespace ConvexOrthogonal.Oracle
open LensCells
variable {D K E : Type} {A : Layout D K E} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} {u v : PoleSpec (Dart E)} {q : State u v}

/-- All the local validity conditions before the requested boundary
summaries are tested. -/
structure Layout.Local (A : Layout D K E) (q : State u v) (r : D → Option Letter)
    (z : K → Item E) (s : Requests A.child) : Prop where
  records : A.Records r z s
  left : Chain.Bounded 3 q.kind.left (A.leftWord r z)
  right : Chain.Bounded 3 q.kind.right (A.rightWord r z)

theorem Layout.Local.interior (h : A.Local q r z s) : LensCells.Interior A r (actual z) :=
  ⟨fun _ hl => (h.records.2.2.1 _ hl).1,h.records.2.2.2.1⟩

theorem Layout.Local.bounded (h : A.Local q r z s) {ds : List D} {t : PathType}
    (row : ChainCells.OnRow A q ds t) : Chain.Bounded 3 t (read r ds) := by
  have sub {zs : List (Atom D K)} (f : List.IsInfix (ds.map Sum.inl) zs) :
      List.IsInfix (read r ds) ((zs.map (fragment r (actual z))).flatten) := by
    obtain ⟨i,j,e⟩ := f
    refine ⟨(i.map (fragment r (actual z))).flatten,(j.map (fragment r (actual z))).flatten,?_⟩
    rw [← e]
    simp [LensCells.read,fragment,Function.comp_def]
  have keep {w : Word} {k} (hz : Chain.Bounded 3 k w) (hi : List.IsInfix (read r ds) w) :
      Chain.Bounded 3 k (read r ds) :=
    ⟨hz.1.infix_of hi,fun e => Nat.le_trans (caps_infix_le hi) (hz.2 e)⟩
  rcases row with ⟨rfl,hl⟩ | ⟨rfl,hr⟩ | ⟨rfl,zs,hz,i,j,rfl,hin⟩
  · exact keep h.left (sub hl)
  · exact keep h.right (sub hr)
  · have hf : CyclicNoPair .F (((i ++ j).map (fragment r (actual z))).flatten) :=
      (h.interior.2 _ hz).2
    rw [List.map_append,List.flatten_append,cyclicNoPair_rotate] at hf
    have hh := sub hin
    rw [List.map_append,List.flatten_append] at hh
    exact ⟨⟨noPair_infix hh ((cyclicNoPair_iff _ _).mp hf).1,by simp⟩,by simp⟩

structure ChainData (D E : Type) where
  cells : ChainCells D
  path : Chain.Path E
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  ports : path.Ports u v
  portU : PortRecord u
  portV : PortRecord v
  role : PairType

structure LensData (D E : Type) where
  cells : LensCells D
  graph : Plane E
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  gu : PoleSpec (Dart E)
  gv : PoleSpec (Dart E)
  hu : 2 ≤ u.outside.length
  hv : 2 ≤ v.outside.length
  iu : Lens.Interface u gu
  iv : Lens.Interface v gv
  du : gu.inside.length = LensCells.degree cells.U
  dv : gv.inside.length = LensCells.degree cells.V
  portU : PortRecord gu
  portV : PortRecord gv
  role : PairType
  fee : Nat

inductive Component (D K E : Type) where
  | frozen (k : K)
  | chain (x : ChainData D E)
  | lens (x : LensData D E)

namespace Component

def material : Component D K E → Material D K
  | .frozen k => .frozen k
  | .chain x => .chain x.cells
  | .lens x => .lens x.cells

def belongs (m : Component D K E) (A : Layout D K E) (i : Item E) : Prop :=
  match m with
  | .frozen k => (A.child k).family i
  | .chain x => i.1 = x.path.graph ∧ i.2.left = x.path.left ∧ i.2.right = x.path.right
  | .lens x => Lens.Embedding.family x.graph i

def Ready (m : Component D K E) (A : Layout D K E) (q : State u v) : Prop :=
  match m with
  | .frozen k => ∀ i, (A.child k).family i →
      i.1.RegularBoundary i.2.left i.2.right ∧ i.1.FollowsRotation ∧ i.1.DartConnected
  | .chain x => x.cells.Located A ∧ ChainCells.OnRow A q x.cells.left x.role.left ∧
      ChainCells.OnRow A q x.cells.right x.role.right
  | .lens x => x.cells.Located A ∧ Lens.Embedding.offset x.graph x.u x.v = some x.fee

def ports (m : Component D K E) (A : Layout D K E) (i : Item E) : Prop :=
  match m with
  | .frozen k => ∃ t : (A.child k).Request, i.2.HasState t ∧
      t.portU = (A.child k).portU ∧ t.portV = (A.child k).portV ∧ t.kind = (A.child k).role
  | .chain x => ∃ t : State x.u x.v, i.2.HasState t ∧
      t.portU = x.portU ∧ t.portV = x.portV ∧ t.kind = x.role
  | .lens x => ∃ t : State x.u x.v, i.2.HasState t ∧ Lens.Aligned t.portU x.portU ∧
      Lens.Aligned t.portV x.portV ∧ t.kind = x.role

structure Installed (m : Component D K E) (A : Layout D K E) (i : Item E) : Prop where
  member : m.belongs A i
  positioned : m.ports A i
  regular : i.1.RegularBoundary i.2.left i.2.right
  follows : i.1.FollowsRotation
  connected : i.1.DartConnected

theorem Installed.state {m : Component D K E} {i : Item E} (h : m.Installed A i) :
    ∃ (u v : PoleSpec (Dart E)) (s : State u v), i.2.HasState s ∧
      Parallel.RegularSides i.2 s.portU s.portV ∧ i.1.FollowsRotation ∧ i.1.DartConnected := by
  have hp := h.positioned
  cases m <;> obtain ⟨t,ht,_⟩ := hp <;>
    exact ⟨_,_,t,ht,h.regular.sides ht.2.2.2.1 ht.2.2.2.2,h.follows,h.connected⟩

def price (m : Component D K E) (r : D → Option Letter) (z : K → Item E) : Nat :=
  match m with
  | .frozen k => Item.cost (z k)
  | .chain x => Layout.charge (x.cells.paid x.path.left.rest.length) r
  | .lens x => x.fee

theorem restore {m : Component D K E} (ready : m.Ready A q) (ok : A.Local q r z s) :
    ∃ i, m.Installed A i ∧ m.material.Restored r z i ∧ Item.cost i = m.price r z := by
  cases m with
  | frozen k =>
    obtain ⟨hf,hs⟩ := ok.records.2.1 k
    obtain ⟨reg,rot,conn⟩ := ready (z k) hf
    exact ⟨z k,⟨hf,⟨s k,hs,ok.records.1 k⟩,reg,rot,conn⟩,.frozen k,rfl⟩
  | lens x =>
    obtain ⟨loc,hc⟩ := ready
    have readout := loc.reads_of_interior ok.interior
    rw [← x.du,← x.dv] at readout
    obtain ⟨G,p,t,w,cost,tr⟩ := Lens.Embedding.restore x.hu x.hv x.iu x.iv x.graph x.role
      x.portU x.portV readout hc
    exact ⟨⟨G,p⟩,⟨w.family_mem,⟨t,w.state,tr.1,tr.2.1,w.state.1.symm.trans w.kind⟩,
      w.regular.boundary w.state.2.2.2.1 w.state.2.2.2.2,w.follows,w.conn⟩,.lens tr,cost⟩
  | chain x =>
    obtain ⟨loc,hl,hr⟩ := ready
    have bal : x.cells.Balanced r := fun j hj => ok.interior.1 _ (loc _ hj)
    obtain ⟨a,hn,hv,el,er,ec⟩ := bal.restore x.path.left.rest.length
    have bl := ok.bounded hl
    have br := ok.bounded hr
    rw [← el] at bl
    rw [← er] at br
    have du : x.u.inside.length = 1 := by simp [x.ports.1]
    have dv : x.v.inside.length = 1 := by simp [x.ports.2]
    let t : State x.u x.v := {
      portU := x.portU, portV := x.portV, kind := x.role
      L := summary a.left, R := summary a.right
      realL := ⟨_,bl.1,rfl⟩, realR := ⟨_,br.1,rfl⟩
      balance := by
        rw [x.portU.alpha_of_single du,x.portV.alpha_of_single dv]
        simp only [summary]
        have := Chain.Assignment.outer_rotation hv
        omega }
    have ha : Chain.Realizes 3 x.path.left.rest.length t a :=
      ⟨hn,hv,Chain.port_match _ du,Chain.port_match _ dv,bl,br,rfl,rfl⟩
    obtain ⟨p,pl,pr,hs,_,l,t',cost⟩ := x.path.lists.realize x.ports ha
    have reg : x.path.graph.RegularBoundary p.left p.right := by
      rw [pl,pr]; exact x.path.lists.regular
    exact ⟨⟨_,p⟩,⟨⟨rfl,pl,pr⟩,⟨t,hs,rfl,rfl,rfl⟩,reg,x.path.lists.follows,
      x.path.lists.connected⟩,.chain (l.trans el) (t'.trans er),cost.trans ec⟩

end Component
end ConvexOrthogonal.Oracle
