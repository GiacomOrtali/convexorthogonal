import ConvexOrthogonal.SeriesParallel.ChainPlane

/-! §4.2, le:23. Read the actual assignment on every edge and both
sectors of each joint. No use of optimality or of shortening is made. -/

namespace ConvexOrthogonal.Chain.Path
open Assignment
variable {E : Type} {G : Plane E} {c : Path E}

def read (s : Shape E) (x : Dart E) : List (Dart E) → Assignment
  | [] => .last (s.turns x)
  | y :: ds => .step (s.turns x) (s.sector y) (s.sector x.twin) (read s y ds)

def readout (c : Path E) (s : Shape E) := read s c.left.start c.left.rest

theorem read_count (s : Shape E) (x : Dart E) (ds : List (Dart E)) :
    (read s x ds).vertices = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons y ds ih => simp [read,vertices,ih]

theorem read_left (s : Shape E) (x : Dart E) (ds : List (Dart E)) :
    (read s x ds).left = (Side.mk x ds).word s := by
  induction ds generalizing x with
  | nil => simp [read,Assignment.left,Side.word,Shape.boundary]
  | cons y ds ih =>
    rw [read,Assignment.left,ih]
    simp [Side.word,Shape.boundary,Shape.chunk,List.append_assoc]

private theorem backwards (s : Shape E) (x : Dart E) : s.turns x.twin = bar (s.turns x) := by
  rcases x with ⟨_,b⟩
  cases b <;> simp [Shape.turns,Dart.twin]

theorem read_right (s : Shape E) (x : Dart E) (ds : List (Dart E)) :
    (read s x ds).right = (opposite ⟨x,ds⟩).word s := by
  induction ds generalizing x with
  | nil =>
    rw [read,Assignment.right,← backwards]
    exact (List.append_nil _).symm
  | cons y ds ih =>
    rw [read,Assignment.right,ih,Side.word,Side.word,(opposite_step x y ds).1,
      (opposite_step x y ds).2,Shape.boundary_append]
    simp [Shape.boundary,Shape.chunk,backwards,List.append_assoc]

theorem read_cost (s : Shape E) (x : Dart E) (ds : List (Dart E)) :
    (read s x ds).cost = ((x :: ds).map (fun d => (s.bends d.1).length)).sum := by
  have turns (d : Dart E) : (s.turns d).length = (s.bends d.1).length := by
    simp [Shape.turns]; split <;> simp
  induction ds generalizing x with
  | nil => simp [read,Assignment.cost,turns]
  | cons y ds ih => simp [read,Assignment.cost,turns,ih]

theorem read_valid (s : Shape E) (x : Dart E) (ds : List (Dart E)) :
    (read s x ds).Valid ↔ ∀ l ∈ joints x ds, SectorSum l s.sector := by
  induction ds generalizing x with
  | nil => simp [read,Valid,joints]
  | cons y ds ih => simp [read,Valid,ih,joints,SectorSum]

theorem Lists.cost (h : c.Lists G) (s : Shape E) :
    (c.readout s).cost = G.cost s := by
  rw [readout,read_cost,Plane.cost,(h.edges.map (fun e => (s.bends e).length)).sum_eq,
    graph,List.map_map]
  rfl

private theorem read_congr {s t : Shape E} (x : Dart E) (ds : List (Dart E))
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

private theorem orient (d : Dart E) (s : Shape E) {w : Word}
    (h : s.bends d.1 = if d.2 then bar w else w) : s.turns d = w := by
  rw [Shape.turns,h]
  split <;> simp

/-- Write arbitrary edge words and paired sectors on the actual darts.
No angle constraint needed at this stage, and no artificial bend bound. -/
theorem write (x : Dart E) (ds : List (Dart E)) (nd : ((x :: ds).map Prod.fst).Nodup)
    (a : Assignment) (h : a.vertices = ds.length) : ∃ s, read s x ds = a := by
  classical
  induction ds generalizing x a with
  | nil =>
    cases a with
    | step => simp [vertices] at h
    | last w =>
      let s : Shape E := ⟨fun _ => none,fun _ => if x.2 then bar w else w⟩
      exact ⟨s,by rw [read,orient x s (w := w) rfl]⟩
  | cons y ds ih =>
    cases a with
    | last => simp [vertices] at h
    | step w u v a =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨t,ht⟩ := ih y tail a (Nat.succ.inj h)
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
      exact ⟨s,by
        rw [read,read_congr y ds turns sectors,ht,orient x s (w := w) (by simp [s])]
        simp [s,neq]⟩

theorem readout_surjective (c : Path E) (a : Assignment) (h : a.vertices = c.left.rest.length) :
    ∃ s, c.readout s = a := write _ _ c.distinct a h

end ConvexOrthogonal.Chain.Path
