import ConvexOrthogonal.SeriesParallel.QShape
import ConvexOrthogonal.SeriesParallel.RegionOrders
import ConvexOrthogonal.GeneralBiconnected.Rows

/-! §§4.4, 5.1. A rooted tree of Q, S, P₂, P₃ operations.
Inputs are real darts, pole incidences and proofs that the two poles
have disjoint dart sets. All rotations and all partial shapes are
generated independently of the table computation. -/
namespace ConvexOrthogonal
open Region Table
variable {E : Type}

inductive Plan (E : Type) : PoleSpec (Dart E) → PoleSpec (Dart E) → Type where
  | edge {u v} (d : Dart E) (hu : u.inside = [d]) (hv : v.inside = [d.twin]) : Plan E u v
  | series {u w w' v} (x : Plan E u w) (y : Plan E w' v) (poles : Separate u v) : Plan E u v
  | both {ua va ub vb u v} (x : Plan E ua va) (y : Plan E ub vb)
      (poles : Separate u v) : Plan E u v
  | six {ua va ub vb uc vc u v} (x : Plan E ua va) (y : Plan E ub vb) (z : Plan E uc vc)
      (poles : Separate u v) : Plan E u v

namespace Plan
variable {u v : PoleSpec (Dart E)}

def edges : {u v : PoleSpec (Dart E)} → Plan E u v → List E
  | _, _, .edge d _ _ => [d.1]
  | _, _, .series x y _ => x.edges ++ y.edges
  | _, _, .both x y _ => x.edges ++ y.edges
  | _, _, .six x y z _ => x.edges ++ y.edges ++ z.edges

def region : {u v : PoleSpec (Dart E)} → Plan E u v → Region E
  | _, _, .edge d _ _ => Q.region d
  | _, _, @Plan.series _ _ w w' _ x y _ => Region.series x.region y.region w w'
  | u, v, @Plan.both _ ua va ub vb _ _ x y _ => Region.both x.region y.region ua va ub vb u v
  | u, v, @Plan.six _ ua va ub vb uc vc _ _ x y z _ =>
      Region.six x.region y.region z.region ua va ub vb uc vc u v

theorem separate (t : Plan E u v) : Separate u v := by
  cases t with
  | edge d h k => exact Q.separate h k
  | series _ _ p | both _ _ p | six _ _ _ p => exact p

theorem tracks (t : Plan E u v) : Tracks t.region t.edges := by
  induction t with
  | edge d h k => exact Q.tracks d
  | series _ _ _ x y => exact x.series y
  | both _ _ _ x y => exact x.both y
  | six _ _ _ _ x y z => exact x.six y z

noncomputable def optimum (t : Plan E u v) : State u v → Cost := Item.table (items t.region)

variable [DecidableEq E]

def finish (three : Bool) (C : State u v → Cost) : Rows u v :=
  Rows.write three (if three then Enumeration.relax C else C)

def evaluate (three : Bool) : {u v : PoleSpec (Dart E)} → Plan E u v → Rows u v
  | _, _, .edge _ _ _ => finish three (Chain.entry (if three then 3 else 4) 0)
  | _, _, .series x y _ =>
      let a := x.evaluate three
      let b := y.evaluate three
      finish three (Enumeration.series (Rows.read a) (Rows.read b))
  | _, _, .both x y _ =>
      let a := x.evaluate three
      let b := y.evaluate three
      finish three (Parallel.bothOrders (Rows.read a) (Rows.read b))
  | _, _, .six x y z _ =>
      let a := x.evaluate three
      let b := y.evaluate three
      let c := z.evaluate three
      finish three (Triple.sixOrders (Rows.read a) (Rows.read b) (Rows.read c))

theorem size (three : Bool) (t : Plan E u v) :
    (t.evaluate three).length ≤ StateCode.bound := by
  cases t <;> rw [evaluate] <;> exact Rows.size _ _

theorem exact (t : Plan E u v) (h : t.edges.Nodup) :
    Rows.read (t.evaluate false) = t.optimum := by
  induction t with
  | edge d hu hv =>
    simp only [evaluate,finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows,optimum,region]
    exact (Q.table hu hv).symm
  | series x y _ ih ig =>
    rw [edges,List.nodup_append] at h
    simp only [evaluate,finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows,ih h.1,ig h.2.1]
    exact funext (Region.series_min x.tracks y.tracks (List.nodup_append.mpr h) x.separate y.separate)
  | @both _ _ _ _ u v x y _ ih ig =>
    rw [edges,List.nodup_append] at h
    simp only [evaluate,finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows,ih h.1,ig h.2.1]
    exact funext (Region.both_min x.tracks y.tracks (List.nodup_append.mpr h) x.separate y.separate)
  | @six _ _ _ _ _ _ u v x y z _ ih ig ik =>
    rw [edges] at h
    obtain ⟨hxy,hz,_⟩ := List.nodup_append.mp h
    obtain ⟨hx,hy,_⟩ := List.nodup_append.mp hxy
    simp only [evaluate,finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows,ih hx,ig hy,ik hz]
    exact funext (Region.six_min x.tracks y.tracks z.tracks h x.separate y.separate z.separate)

theorem closed (t : Plan E u v) (h : t.edges.Nodup) :
    Closed t.optimum (Rows.read (t.evaluate true)) := by
  induction t with
  | edge d hu hv =>
    simp only [evaluate,finish,↓reduceIte,optimum,region,Q.table hu hv]
    exact Rows.closed (chain_closed (by rw [hu]; rfl) (by rw [hv]; rfl) 0)
  | series x y _ ih ig =>
    rw [edges] at h
    obtain ⟨hx,hy,_⟩ := List.nodup_append.mp h
    simp only [optimum,region,evaluate,finish,↓reduceIte]
    rw [← funext (Region.series_min x.tracks y.tracks h x.separate y.separate)]
    exact Rows.closed (series_closed (ih hx) (ig hy))
  | @both _ _ _ _ u v x y _ ih ig =>
    rw [edges] at h
    obtain ⟨hx,hy,_⟩ := List.nodup_append.mp h
    simp only [optimum,region,evaluate,finish,↓reduceIte]
    rw [← funext (Region.both_min (u := u) (v := v) x.tracks y.tracks h x.separate y.separate)]
    exact Rows.closed (both_closed (ih hx) (ig hy))
  | @six _ _ _ _ _ _ u v x y z _ ih ig ik =>
    rw [edges] at h
    obtain ⟨hxy,hz,_⟩ := List.nodup_append.mp h
    obtain ⟨hx,hy,_⟩ := List.nodup_append.mp hxy
    simp only [optimum,region,evaluate,finish,↓reduceIte]
    rw [← funext (Region.six_min (u := u) (v := v)
      x.tracks y.tracks z.tracks h x.separate y.separate z.separate)]
    exact Rows.closed (six_closed (ih hx) (ig hy) (ik hz))

end Plan
end ConvexOrthogonal
