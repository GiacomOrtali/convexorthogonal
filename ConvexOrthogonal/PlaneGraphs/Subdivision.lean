import ConvexOrthogonal.Preliminaries.Embedding
import ConvexOrthogonal.PlaneGraphs.Network

/-!
# §3.2 and §3.3, the subdivision G* (`de:11`, `le:12`)

A virtual corner records its original edge, position in forward order and
side. There is one common list of positions on each edge. Reading an edge
backwards reverses that list. Suppression takes all non-flat sectors on the
forward side as bends and proves that the other side gives the required word.
-/
namespace ConvexOrthogonal.Plane

abbrev SubDart (E : Type) := Sum (Dart E) (E × Nat × Bool)

variable {E : Type}

def virtualPair (e : E) (i : Nat) : SubDart E × SubDart E :=
  (.inr (e, i, false), .inr (e, i, true))

variable [DecidableEq E] (G : Plane E)

def positions (e : E) : List Nat := List.range (G.slots e)

def visit (d : Dart E) : List (SubDart E) :=
  .inl d :: (if d.2 then (G.positions d.1).reverse else G.positions d.1).map
    (fun i => .inr (d.1, i, d.2))

def subdivision : Layout (SubDart E) where
  real := G.vertices.map (List.map Sum.inl)
  virtual := G.edges.flatMap (fun e => (G.positions e).map (virtualPair e))
  inner := G.inner.map (List.flatMap G.visit)
  outer := G.outer.flatMap G.visit

def expandFace (q : PathType × List (Dart E)) : PathType × List (SubDart E) :=
  (q.1, q.2.flatMap G.visit)

theorem subdivision_faces : G.subdivision.faces = G.faces.map G.expandFace := by
  simp [Layout.faces, faces, subdivision, expandFace, Function.comp_def]

variable {G : Plane E}

theorem subdivision_degree (h : G.Incidences) : G.subdivision.HasMinDegree := by
  intro l hl
  obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hl
  rw [List.length_map]
  exact h.degree l hmem

theorem mem_real {l : List (Dart E)} (h : l ∈ G.vertices) :
    l.map Sum.inl ∈ G.subdivision.vertices :=
  List.mem_append_left _ (List.mem_map.mpr ⟨l, h, rfl⟩)

theorem mem_virtual {e : E} (he : e ∈ G.edges) {i : Nat} (hi : i ∈ G.positions e) :
    [.inr (e, i, false), .inr (e, i, true)] ∈ G.subdivision.vertices := by
  have hm : virtualPair e i ∈ G.subdivision.virtual :=
    List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

theorem subdivision_covered (h : G.Incidences) : G.subdivision.Covered := by
  intro q hq d hd
  rw [subdivision_faces] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a, ha, had⟩ := List.mem_flatMap.mp hd
  rcases List.mem_cons.mp had with rfl | hv
  · obtain ⟨l, hl, hal⟩ := h.covered p hp a ha
    exact ⟨_, mem_real hl, List.mem_map.mpr ⟨a, hal, rfl⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have pos : i ∈ G.positions a.1 := by
      split at hi
      · exact List.mem_reverse.mp hi
      · exact hi
    refine ⟨_, mem_virtual (h.listed p hp a ha) pos, ?_⟩
    cases a with
    | mk e b => cases b <;> simp

/-- Opposite readings of the same degree-two sectors. -/
def Opposite (G : Plane E) (r : SubDart E → Option Letter) : Prop :=
  ∀ e ∈ G.edges, ∀ i ∈ G.positions e,
    r (.inr (e,i,true)) = (r (.inr (e,i,false))).map Letter.flip

variable {r : SubDart E → Option Letter}

private theorem degree_two (x y : Option Letter) :
    sectorSize x + sectorSize y = 4 ↔ y = x.map Letter.flip := by
  match x, y with
  | none, none | none, some .T | none, some .F
  | some .T, none | some .T, some .T | some .T, some .F
  | some .F, none | some .F, some .T | some .F, some .F => decide

theorem subdivision_vertices :
    (∀ l ∈ G.subdivision.vertices, SectorSum l r) ↔
      (∀ l ∈ G.vertices, SectorSum l (fun d => r (.inl d))) ∧ G.Opposite r := by
  constructor
  · intro h
    constructor
    · intro l hl
      have hh := h _ (mem_real hl)
      simpa only [SectorSum, List.map_map, Function.comp_def] using hh
    · intro e he i hi
      have hh := h _ (mem_virtual he hi)
      apply (degree_two _ _).mp
      simpa [SectorSum] using hh
  · rintro ⟨h, opp⟩ l hl
    rcases List.mem_append.mp hl with hr | hv
    · obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hr
      simpa only [SectorSum, List.map_map, Function.comp_def] using h l hmem
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpe
      simpa [SectorSum, virtualPair] using (degree_two _ _).mpr (opp e he i hi)

/-- Delete the virtual vertices, including all unused slots. -/
def unsplit (G : Plane E) (r : SubDart E → Option Letter) : Shape E where
  sector d := r (.inl d)
  bends e := (G.positions e).filterMap (fun i => r (.inr (e, i, false)))

theorem unsplit_fits (G : Plane E) (r : SubDart E → Option Letter) :
    G.Fits (G.unsplit r) := by
  intro e _
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp [positions])

theorem unsplit_visit (opp : G.Opposite r) (d : Dart E) (hd : d.1 ∈ G.edges) :
    (G.visit d).filterMap r = (G.unsplit r).chunk d := by
  rcases d with ⟨e, b⟩
  have hturn :
      ((if b then (G.positions e).reverse else G.positions e).map
        (fun i => Sum.inr (e, i, b))).filterMap r = (G.unsplit r).turns (e, b) := by
    cases b with
    | false => simp [Shape.turns, unsplit, List.filterMap_map, Function.comp_def]
    | true =>
      have eq : (G.positions e).map (fun i => r (.inr (e,i,true))) =
          (G.positions e).map (fun i => (r (.inr (e,i,false))).map Letter.flip) :=
        List.map_congr_left (opp e hd)
      have := congrArg (List.filterMap id) eq
      simp only [List.filterMap_map, Function.comp_def, id_eq] at this
      simp [Shape.turns, unsplit, List.filterMap_map, Function.comp_def, this,
        bar, List.filterMap_reverse, List.map_reverse, List.map_filterMap]
  change (Sum.inl (e,b) :: _).filterMap r = (r (.inl (e,b))).toList ++ _
  cases h : r (.inl (e,b)) with
  | none => rw [List.filterMap_cons_none h]; exact hturn
  | some x => rw [List.filterMap_cons_some h, hturn]; rfl

theorem unsplit_boundary (opp : G.Opposite r) (l : List (Dart E))
    (hl : ∀ d ∈ l, d.1 ∈ G.edges) :
    strip ((l.flatMap G.visit).map r) = (G.unsplit r).boundary l := by
  simp only [strip, List.filterMap_map, Function.comp_def, id_eq, List.filterMap_flatMap,
    Shape.boundary]
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, unsplit_visit opp d (hl d (by simp))]
    rw [ih (fun x hx => hl x (by simp [hx]))]

theorem sectors_iff (h : G.Incidences) (outerTest : Bool := true) :
    G.subdivision.Sectors r outerTest ↔ G.Opposite r ∧ G.Convex (G.unsplit r) outerTest := by
  unfold Layout.Sectors
  rw [subdivision_vertices, subdivision_faces]
  constructor
  · rintro ⟨⟨hv, opp⟩, hf⟩
    refine ⟨opp, hv, ?_⟩
    intro q hq
    have hs := hf _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simpa only [expandFace, unsplit_boundary opp q.2 (h.listed q hq)] using hs
  · rintro ⟨opp, hv, hf⟩
    refine ⟨⟨hv, opp⟩, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa only [expandFace, unsplit_boundary opp q.2 (h.listed q hq)] using hf q hq

omit [DecidableEq E] in
private theorem virtual_cost (e : E) (is : List Nat)
    (h : ∀ i ∈ is, r (.inr (e,i,true)) = (r (.inr (e,i,false))).map Letter.flip) :
    ((is.map (virtualPair e)).map (fun v => virtualBends [v.1,v.2] r)).sum =
      ((is.filterMap (fun i => r (.inr (e,i,false)))).length : Int) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [List.map_cons, List.map_cons, List.sum_cons, ht]
    cases hx : r (.inr (e,i,false)) <;>
      simp [virtualBends, virtualPair, hi, hx] <;> omega

theorem unsplit_cost (opp : G.Opposite r) :
    G.subdivision.bends r = (G.cost (G.unsplit r) : Int) := by
  unfold Layout.bends subdivision cost unsplit
  unfold Opposite at opp
  generalize G.edges = es at opp ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := virtual_cost (r := r) e (G.positions e) (opp e (by simp))
    have ht := ih (fun f hf => opp f (by simp [hf]))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, he, ht,
      List.map_cons, List.sum_cons, Int.natCast_add]

/-- §3.3, `le:12`, suppressing virtual vertices. -/
theorem suppress {outerTest : Bool} (h : G.Incidences) {r : SubDart E → Option Letter}
    (hr : G.subdivision.Sectors r outerTest) :
    ∃ s, G.Convex s outerTest ∧ G.Fits s ∧ (G.cost s : Int) = G.subdivision.bends r := by
  obtain ⟨opp, hc⟩ := (sectors_iff h outerTest).mp hr
  exact ⟨_, hc, unsplit_fits G r, (unsplit_cost opp).symm⟩

/-- Place bends in order at the first available positions, leaving all
other sectors along each edge flat. -/
def splitSectors (s : Shape E) : SubDart E → Option Letter
  | .inl d => s.sector d
  | .inr (e,i,false) => (s.bends e)[i]?
  | .inr (e,i,true) => (s.bends e)[i]?.map Letter.flip

theorem split_opposite (G : Plane E) (s : Shape E) : G.Opposite (splitSectors s) :=
  fun _ _ _ _ => rfl

private theorem read_slots (w : Word) (n : Nat) (hw : w.length ≤ n) :
    (List.range n).filterMap (fun i => w[i]?) = w := by
  induction n generalizing w with
  | zero =>
    have hw' : w = [] := by simpa using hw
    rw [hw']
    rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    cases w with
    | nil =>
      simp [List.filterMap_map, Function.comp_def]
    | cons x w =>
      have h := ih w (by simpa using hw)
      simp [List.filterMap_map, Function.comp_def, h]

variable {s : Shape E}

theorem split_bends (hf : G.Fits s) (e : E) (he : e ∈ G.edges) :
    (G.unsplit (splitSectors s)).bends e = s.bends e :=
  read_slots _ _ (hf e he)

theorem split_boundary (hf : G.Fits s) (l : List (Dart E)) (hl : ∀ d ∈ l, d.1 ∈ G.edges) :
    (G.unsplit (splitSectors s)).boundary l = s.boundary l := by
  unfold Shape.boundary
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih (fun x hx => hl x (by simp [hx]))]
    unfold Shape.chunk Shape.turns
    rw [split_bends hf d.1 (hl d (by simp))]
    rfl

theorem split_cost (hf : G.Fits s) :
    G.subdivision.bends (splitSectors s) = (G.cost s : Int) := by
  rw [unsplit_cost (split_opposite G s)]
  unfold cost
  exact congrArg (fun l : List Nat => (l.sum : Int))
    (List.map_congr_left (fun e he => congrArg List.length (split_bends hf e he)))

/-- §3.3, `le:12`, expansion into the fixed subdivision. -/
theorem subdivide {outerTest : Bool} (h : G.Incidences) {s : Shape E} (hs : G.Convex s outerTest) (hf : G.Fits s) :
    ∃ r, G.subdivision.Sectors r outerTest ∧ G.subdivision.bends r = (G.cost s : Int) := by
  refine ⟨splitSectors s, (sectors_iff h outerTest).mpr ⟨split_opposite G s, hs.1, ?_⟩, split_cost hf⟩
  intro q hq
  simpa only [split_boundary hf q.2 (h.listed q hq)] using hs.2 q hq

end ConvexOrthogonal.Plane
