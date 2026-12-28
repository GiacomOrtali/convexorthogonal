import ConvexOrthogonal.SeriesParallel.ArrayLookup

/-!
§4.5 co:closure. Count the sparse implementation. The edge key set
is filtered once. The complement keys are projected separately for
each of the 81 sector splits. Only surviving pairs reach the face test.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {D : Type} [DecidableEq D] {u v : PoleSpec D}

def activeKeys (f : Key → Run Cost) :=
  let priced := Run.each keys fun x => (f x).map (fun c => c.map (x,·))
  (priced.map (List.filterMap id)).pay .active keys.length

theorem active_out (f : Key → Run Cost) :
    (activeKeys f).out = active (fun k => (f k).out) := by
  simp [activeKeys,active,List.filterMap_map]

theorem active_bound {f : Key → Run Cost} {a : Nat} (h : ∀ x, (f x).Limited a) :
    (activeKeys f).Limited (keys.length*a + keys.length) := by
  unfold activeKeys
  apply Run.Limited.pay
  apply Run.Limited.map
  exact Run.limited_each (fun x _ => (h x).map _)

theorem active_size (f : Key → Run Cost) : (activeKeys f).out.length ≤ keys.length := by
  rw [active_out]
  exact List.length_filterMap_le _ _

def edge (x : Key) :=
  Run.winner (Chain.words 7) fun w =>
    (Run.pure (if Chain.Bounded 4 .O w ∧ (summary w,summary (bar w)) = x
      then some w.length else none)).pay .test

theorem edge_out (x : Key) : (edge x).out = edgeLookup x := by
  simp only [edge,Run.winner_out,Run.pay_out,Run.pure_out,edgeLookup]

theorem edge_bound (x : Key) : (edge x).Limited (255*(1+2)) := by
  have n : (Chain.words 7).length ≤ 255 := by
    have := Chain.words_count 7
    omega
  exact Run.limited_winner (fun _ _ => (Run.free _).pay .test) n

def projection (mode : Bool) (C : Rows u v) (a : Split) (x : Key) :=
  (Run.winner (Enumeration.all u v) fun q =>
    Run.attempt ((Run.pure (allowed mode a x q)).pay .test) (fun _ => read C q)).pay .enumerate

theorem projection_out (mode : Bool) (C : Rows u v) (a : Split) (x : Key) :
    (projection mode C a x).out = project mode (Rows.read C) a x := by
  simp only [projection,Run.winner_out,Run.pay_out,Run.attempt_out,Run.pure_out,read_out,project]

def projectionLimit := StateCode.bound * (1+readLimit+2) + 1

theorem projection_bound {C : Rows u v} (h : C.length ≤ StateCode.bound)
    (mode : Bool) (a : Split) (x : Key) : (projection mode C a x).Limited projectionLimit := by
  unfold projection projectionLimit
  apply Run.Limited.pay
  apply Run.limited_winner _ (Enumeration.length_bound ..)
  intro q _
  exact ((Run.free _).pay .test).attempt (read_bound h q)


end ConvexOrthogonal.SPQR.Meter
