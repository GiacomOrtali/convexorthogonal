import ConvexOrthogonal.GeneralBiconnected.OraclePortSelection

/-! §5.3, the common angle list used when scanning port records.
Restore the individual exterior sectors at both parent poles. The
resulting function on named darts reads both parent records and
all child records simultaneously. -/
namespace ConvexOrthogonal.Oracle.Angles
open PartialShape
variable {E : Type} {G H : Plane E} {u v p : PoleSpec (Dart E)} {q : State u v}
  {l r : Side E} {b : Series.Branch H} {i : Item E} {g : Dart E → Nat}

def Different (u v : PoleSpec (Dart E)) :=
  ∀ d ∈ u.inside ++ u.outside, d ∉ v.inside ++ v.outside

def Ordinary (l r : Side E) (ds : List (Dart E)) :=
  r.start ∉ ds ∧ l.start ∉ ds

/-- Only the angular tests at the vertices and the two given records.
In particular there is no condition on the faces or bends. -/
structure CommonAngles (G : Plane E) (l r : Side E) (q : State u v)
    (g : Dart E → Nat) : Prop where
  portU : q.portU.sectors = (next q.portU.order).map g
  portV : q.portV.sectors = (next q.portV.order).map g
  vertex : ∀ ds ∈ G.vertices, Ordinary l r ds →
    (∀ n ∈ ds.map g, 0 < n) ∧ (ds.map g).sum = 4

theorem common (ports : Ports q i) (fu : Fresh i u) (fv : Fresh i v)
    (dis : Different u v) :
    ∃ g, CommonAngles i.1 i.2.left i.2.right q g ∧ Agrees i g := by
  classical
  obtain ⟨fU,eU,uOK⟩ := trace ports.2.1 (.inl rfl) fu
  obtain ⟨fV,eV,vOK⟩ := trace ports.2.2 (.inr rfl) fv
  let g (d : Dart E) := if d ∈ q.portU.order then fU d
    else if d ∈ q.portV.order then fV d else (i.2.angle d).toNat
  have ok : Agrees i g := by
    intro d mem nr nl
    unfold g
    split
    · exact uOK d mem nr nl
    split
    · exact vOK d mem nr nl
    · rfl
  refine ⟨g,⟨?_,?_,?_⟩,ok⟩
  · rw [eU]
    exact List.map_congr_left fun d hd =>
      (ite_eq_left ((next_perm _).mem_iff.mp hd)).symm
  · rw [eV]
    apply List.map_congr_left
    intro d hd
    have mv := (next_perm _).mem_iff.mp hd
    have nu : d ∉ q.portU.order := fun hu =>
      dis d (q.portU.order_perm.mem_iff.mp hu) (q.portV.order_perm.mem_iff.mp mv)
    simp [g,nu,mv]
  · intro ds mem ordinary
    have eq : ds.map g = i.2.angles ds := by
      exact List.map_congr_left fun d hd => ok d
        (i.2.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,mem,hd⟩))
        (fun e => ordinary.1 (e ▸ hd)) (fun e => ordinary.2 (e ▸ hd))
    rw [eq]
    obtain ⟨d,xs,rfl⟩ := List.exists_cons_of_ne_nil (show ds ≠ [] from by
      intro h; have := i.2.sectors ds mem; simp [h] at this)
    have po : PoleOrder i.1 d (d :: xs) := ⟨rfl,[],_,mem,List.append_nil _⟩
    refine ⟨?_,po.sum i.2⟩
    intro n mn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mn
    have := po.positive i.2 e he
    omega

def AtCut {p : PoleSpec (Dart E)} (a : PortRecord p) (b : Series.Branch H)
    (rest : List (Dart E)) :=
  ∃ x y, a.block = x ++ b.darts ++ y ∧ rest = y ++ a.rest ++ x

/-- One oriented pole. The exterior list is fixed independently of
the angular assignment. On the parent boundary the complementary
block is kept in its prescribed cyclic order. -/
structure Place (G : Plane E) (l r : Side E) (q : State u v) (b : Series.Branch H)
    (p : PoleSpec (Dart E)) where
  rest : List (Dart E)
  block : b.darts.Perm p.inside
  outside : rest.Perm p.outside
  position : (PoleOrder G b.d (b.darts ++ rest) ∧ Ordinary l r (b.darts ++ rest)) ∨
    AtCut q.portU b rest ∨ AtCut q.portV b rest

namespace Place
variable (M : Place G l r q b p)

private theorem main_vertex {ds : List (Dart E)}
    (global : CommonAngles G l r q g) (po : PoleOrder G b.d ds)
    (o : Ordinary l r ds) : (∀ n ∈ ds.map g, 0 < n) ∧ (ds.map g).sum = 4 := by
  obtain ⟨_,x,y,h,rfl⟩ := po
  have eq := List.perm_append_comm (l₁:=y) (l₂:=x)
  have old := global.vertex _ h ⟨fun m => o.1 (eq.mem_iff.mpr m),
    fun m => o.2 (eq.mem_iff.mpr m)⟩
  exact ⟨fun _ h => old.1 _ ((eq.map _).mem_iff.mp h),(eq.map _).sum_eq.trans old.2⟩

private theorem pole_vertex {s : PoleSpec (Dart E)} {a : PortRecord s}
    {rest : List (Dart E)} (read : a.sectors = (next a.order).map g)
    (cut : AtCut a b rest) :
    (∀ n ∈ (b.darts ++ rest).map g, 0 < n) ∧ ((b.darts ++ rest).map g).sum = 4 := by
  obtain ⟨x,y,h,rfl⟩ := cut
  have perm : (b.darts ++ (y ++ a.rest ++ x)).Perm a.order := by
    rw [PortRecord.order,h]
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=b.darts ++ y ++ a.rest) (l₂:=x))
  have eq : ((b.darts ++ (y ++ a.rest ++ x)).map g).Perm a.sectors := by
    rw [read]; exact (perm.trans (next_perm _).symm).map _
  exact ⟨fun n hn => a.positive n (eq.mem_iff.mp hn),eq.sum_eq.trans a.total⟩

theorem valid (global : CommonAngles G l r q g) :
    (∀ n ∈ (b.darts ++ M.rest).map g, 0 < n) ∧ ((b.darts ++ M.rest).map g).sum = 4 := by
  rcases M.position with ⟨h,o⟩ | h | h
  · exact main_vertex global h o
  · exact pole_vertex global.portU h
  · exact pole_vertex global.portV h

def record (global : CommonAngles G l r q g) : PortRecord p where
  block := b.darts
  rest := M.rest
  sectors := (next (b.darts ++ M.rest)).map g
  block_perm := M.block
  rest_perm := M.outside
  sizes := by rw [List.length_map,(next_perm _).length_eq]
  positive := fun n hn => (M.valid global).1 n (((next_perm _).map _).mem_iff.mp hn)
  total := ((next_perm _).map _).sum_eq.trans (M.valid global).2

variable (T : Place i.1 i.2.left i.2.right q b p)

include T in
theorem frame : Frame i q b p := by
  refine ⟨T.block,?_⟩
  rcases T.position with ⟨h,_⟩ | ⟨x,y,h,e⟩ | ⟨x,y,h,e⟩
  · exact .inl ⟨_,h,T.outside⟩
  · exact .inr (.inl ⟨x,y,h,e ▸ T.outside⟩)
  · exact .inr (.inr ⟨x,y,h,e ▸ T.outside⟩)

private theorem tail {s : PoleSpec (Dart E)} {a : PortRecord s} {d}
    {rest : List (Dart E)} (read : a.sectors = (next a.order).map g)
    (cut : AtCut a b rest) (h : i.2.MatchesAt d a) : b.tail.map g = i.2.angles b.tail := by
  obtain ⟨x,y,hx,_⟩ := cut
  obtain ⟨ds,eq⟩ := List.head?_eq_some_iff.mp h.spec.1.1
  have he := (inside read eq).symm.trans h.spec.2.1
  rw [eq,List.drop_succ_cons,List.drop_zero] at he
  apply List.map_congr_left
  intro t ht
  have sub : t ∈ a.block.drop 1 := by
    rw [hx,Series.Branch.darts]
    cases x <;> simp [ht]
  rw [eq,List.drop_succ_cons,List.drop_zero] at sub
  exact List.map_inj_left.mp he _ sub

theorem read (ports : Ports q i) (global : CommonAngles i.1 i.2.left i.2.right q g)
    (ok : Agrees i g) : Read i b (T.record global) := by
  refine ⟨rfl,?_,g,rfl,ok⟩
  rw [inside (a:=T.record global) (g:=g) (ds:=b.tail) (d:=b.d) rfl rfl]
  rcases T.position with ⟨h,o⟩ | h | h
  · obtain ⟨_,x,y,hv,e⟩ := h
    apply List.map_congr_left
    intro d hd
    have mem : d ∈ b.darts ++ T.rest :=
      List.mem_append_left _ (List.mem_cons_of_mem _ hd)
    have he : d ∈ x ++ y := List.perm_append_comm.mem_iff.mp (e.symm ▸ mem)
    exact ok d (i.2.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hv,he⟩))
      (fun e => o.1 (e ▸ mem)) (fun e => o.2 (e ▸ mem))
  · exact tail global.portU h ports.2.1
  · exact tail global.portV h ports.2.2

end Place
end ConvexOrthogonal.Oracle.Angles
