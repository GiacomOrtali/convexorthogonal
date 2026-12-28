import ConvexOrthogonal.SeriesParallel.ChainPlaneShape

/-! §§4.2,5.6 le:23. Executable writing of a chain in either
orientation, with its precise state and bend count. -/
namespace ConvexOrthogonal.Chain.Path
open Assignment
variable {E : Type} {G : Plane E} {c : Path E}
  {u v : PoleSpec (Dart E)} {s : State u v}

private theorem read_paint_congr {s t : Shape E} (x : Dart E) (ds : List (Dart E))
    (turns : ∀ i ∈ x :: ds, s.turns i = t.turns i)
    (sectors : ∀ i ∈ (joints x ds).flatten, s.sector i = t.sector i) :
    read s x ds = read t x ds := by
  induction ds generalizing x with
  | nil => rw [read,read,turns _ List.mem_cons_self]
  | cons y ds ih =>
    rw [read,read,turns _ List.mem_cons_self,sectors y (by simp [joints]),
      sectors x.twin (by simp [joints])]
    exact congrArg _ (ih y (fun _ h => turns _ (List.mem_cons_of_mem _ h))
      (fun _ h => sectors _ (by simp [joints,h])))

private theorem orient_paint (d : Dart E) (s : Shape E) {w : Word}
    (h : s.bends d.1 = if d.2 then bar w else w) : s.turns d = w := by
  rw [Shape.turns,h]
  split <;> simp

/- Write arbitrary edge words and paired sectors on the actual darts.
No angle constraint needed at this stage, and no artificial bend bound. -/
variable [DecidableEq E]

def paint (x : Dart E) : List (Dart E) → Assignment → Shape E
  | [], .last w => ⟨fun _ => none,fun _ => if x.2 then bar w else w⟩
  | y :: ds, .step w u v a =>
      let t := paint y ds a
      ⟨fun d => if d = y then u else if d = x.twin then v else t.sector d,
       fun e => if e = x.1 then (if x.2 then bar w else w) else t.bends e⟩
  | _, _ => ⟨fun _ => none,fun _ => []⟩

theorem read_paint (x : Dart E) (ds : List (Dart E)) (nd : ((x :: ds).map Prod.fst).Nodup)
    (a : Assignment) (h : a.vertices = ds.length) : read (paint x ds a) x ds = a := by
  induction ds generalizing x a with
  | nil =>
    cases a with
    | step => simp [vertices] at h
    | last w =>
      let s : Shape E := ⟨fun _ => none,fun _ => if x.2 then bar w else w⟩
      change read s x [] = _
      rw [read,orient_paint x s (w := w) rfl]
  | cons y ds ih =>
    cases a with
    | last => simp [vertices] at h
    | step w u v a =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      let t := paint y ds a
      have ht : read t y ds = a := ih y tail a (Nat.succ.inj h)
      let s : Shape E :=
        ⟨fun d => if d = y then u else if d = x.twin then v else t.sector d,
         fun e => if e = x.1 then (if x.2 then bar w else w) else t.bends e⟩
      have neq : x.twin ≠ y := by
        intro he
        exact out (List.mem_map.mpr ⟨y,List.mem_cons_self,by rw [← he]; rfl⟩)
      have turns (i) (hi : i ∈ y :: ds) : s.turns i = t.turns i := by
        have ne : i.1 ≠ x.1 := fun e => out (List.mem_map.mpr ⟨_,hi,e⟩)
        simp [Shape.turns,s,ne]
      have joints_nd : (joints x (y :: ds)).flatten.Nodup := by
        let c : Path E := ⟨⟨x,y :: ds⟩,nd⟩
        have hn := c.lists.partition.vertices.symm.nodup
          (Plane.darts_nodup _ c.lists.partition.unique)
        exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
      have sectors (i) (hi : i ∈ (joints y ds).flatten) : s.sector i = t.sector i := by
        have ny : i ≠ y := fun he => (List.nodup_cons.mp joints_nd).1
          (List.mem_cons_of_mem _ (he ▸ hi))
        have nx : i ≠ x.twin := fun he =>
          (List.nodup_cons.mp (List.nodup_cons.mp joints_nd).2).1 (he ▸ hi)
        simp [s,ny,nx]
      change read s x (y :: ds) = _
      rw [read,read_paint_congr y ds turns sectors,ht,orient_paint x s (w := w) (by simp [s])]
      simp [s,neq]

private def emittedAngle (c : Path E) (z : Shape E) (d : Dart E) : Int := by
  exact if d ∈ c.middle.flatten then sectorSize (z.sector d) else 4

private theorem emitted_interior {d : Dart E} {z : Shape E} (h : d ∈ c.middle.flatten) :
    c.emittedAngle z d = sectorSize (z.sector d) := by
  simp [emittedAngle,h]

private theorem emitted_ends (c : Path E) (z : Shape E) :
    c.emittedAngle z c.right.start = 4 ∧ c.emittedAngle z c.left.start = 4 := by
  simp [emittedAngle,c.poles.1,c.poles.2]

def Lists.draw (h : c.Lists G) (z : Shape E) {k : PairType}
    (val : (c.readout z).Valid) (bl : Admissible k.left (c.readout z).left)
    (br : Admissible k.right (c.readout z).right) : PartialShape G where
  shape := z
  angle := c.emittedAngle z
  left := c.left
  right := c.right
  kind := k
  partition := h.partition
  euler := h.euler
  sectors := by
    intro l hl
    rcases h.vertex.mp hl with rfl | rfl | hm
    · simp [(c.emitted_ends z).1]
    · simp [(c.emitted_ends z).2]
    · have eq : l.map (c.emittedAngle z) = l.map (sectorSize ∘ z.sector) :=
        List.map_congr_left (fun d hd => emitted_interior (List.mem_flatten.mpr ⟨_,hm,hd⟩))
      rw [eq]
      exact (read_valid z c.left.start c.left.rest).mp val _ hm
  sizes := by
    intro d _
    unfold emittedAngle
    split
    · have := sectorSize_bounds (z.sector d)
      omega
    · decide
  internal := by simp [h.inner]
  cut := h.outer
  left_measured := fun _ hd => emitted_interior
    (c.internal_darts.mem_iff.mpr (List.mem_append_left _ hd))
  right_measured := fun _ hd => emitted_interior
    (c.internal_darts.mem_iff.mpr (List.mem_append_right _ hd))
  left_ok := by rw [readout,read_left] at bl; exact bl
  right_ok := by rw [readout,read_right] at br; exact br

def Lists.render (h : c.Lists G) (ends : c.Ports u v) {a : Assignment} {k : Nat}
    (ha : Realizes k c.left.rest.length s a) :
    {p : PartialShape G // p.left = c.left ∧ p.right = c.right ∧ p.HasState s ∧
      c.readout p.shape = a ∧ p.L = a.left ∧ p.R = a.right ∧ G.cost p.shape = a.cost} := by
  let z := paint c.left.start c.left.rest a
  have eq : c.readout z = a := read_paint _ _ c.distinct a ha.1
  have hrz : Realizes k c.left.rest.length s (c.readout z) := eq.symm ▸ ha
  obtain ⟨_,val,mu,mv,hl,hr,el,er⟩ := hrz
  let p := h.draw z (k := s.kind) val hl.1 hr.1
  have l : p.L = (c.readout z).left := (read_left z c.left.start c.left.rest).symm
  have r : p.R = (c.readout z).right := (read_right z c.left.start c.left.rest).symm
  refine ⟨p,rfl,rfl,?_,eq,l.trans (congrArg Assignment.left eq),
    r.trans (congrArg Assignment.right eq),(h.cost z).symm.trans (congrArg Assignment.cost eq)⟩
  refine ⟨rfl,(congrArg summary l).trans el,(congrArg summary r).trans er,?_,?_⟩
  · rw [ends.1] at mu
    refine ⟨[c.right.start],⟨rfl,[],_,h.vertex.mpr (.inl rfl),rfl⟩,?_⟩
    change s.portU.Matches _ [] (c.emittedAngle z c.right.start).toNat
    rw [(c.emitted_ends z).1]
    exact mu
  · rw [ends.2] at mv
    refine ⟨[c.left.start],⟨rfl,[],_,h.vertex.mpr (.inr (.inl rfl)),rfl⟩,?_⟩
    change s.portV.Matches _ [] (c.emittedAngle z c.left.start).toNat
    rw [(c.emitted_ends z).2]
    exact mv

end ConvexOrthogonal.Chain.Path
