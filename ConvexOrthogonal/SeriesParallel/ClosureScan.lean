import ConvexOrthogonal.SeriesParallel.RealClosure

/-! §4.5 co:closure. A finite scan on summaries and sector splits.
The domain is an explicit superset of realizable keys. Each rejected
or unavailable key contributes infinity. The two tables are the inputs,
so the scan never looks inside a partial representation. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table

def turns : List Turn := [none,some .T,some .F]
def splits : List Split := turns.flatMap fun i => turns.flatMap fun j =>
  turns.flatMap fun k => turns.map fun l => ⟨i,j,k,l⟩

theorem mem_turns (x : Turn) : x ∈ turns := by
  match x with | none | some .T | some .F => decide

theorem mem_splits (a : Split) : a ∈ splits := by
  exact List.mem_flatMap.mpr ⟨a.ui,mem_turns _,
    List.mem_flatMap.mpr ⟨a.vi,mem_turns _,
    List.mem_flatMap.mpr ⟨a.uo,mem_turns _,List.mem_map.mpr ⟨a.vo,mem_turns _,rfl⟩⟩⟩⟩

def summaries : List Summary := (List.range 11).flatMap fun (i : Nat) =>
  turns.flatMap fun a => turns.map fun b => ⟨(i : Int) - 5,a,b⟩

abbrev Key := Summary × Summary
def keys : List Key := summaries.flatMap fun l => summaries.map fun r => (l,r)
def key (x : Sides) : Key := (summary x.L,summary x.R)

theorem mem_summaries {w : Word} (h : -5 ≤ rot w ∧ rot w ≤ 5) : summary w ∈ summaries := by
  refine List.mem_flatMap.mpr ⟨(rot w + 5).toNat,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨w.head?,mem_turns _,List.mem_map.mpr ⟨w.getLast?,mem_turns _,?_⟩⟩⟩
  unfold summary
  congr 1
  omega

theorem mem_keys {x : Sides} (l : -5 ≤ rot x.L ∧ rot x.L ≤ 5)
    (r : -5 ≤ rot x.R ∧ rot x.R ≤ 5) : key x ∈ keys :=
  List.mem_flatMap.mpr ⟨_,mem_summaries l,List.mem_map.mpr ⟨_,mem_summaries r,rfl⟩⟩

theorem scan_size : splits.length = 81 ∧ summaries.length = 99 ∧ keys.length = 99*99 := by
  have n : summaries.length = 99 := by decide
  refine ⟨by decide,n,?_⟩
  have m (xs : List Summary) :
      (xs.flatMap fun l => summaries.map fun r => (l,r)).length = xs.length * 99 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map,n,ih,List.length_cons,Nat.succ_mul]
      omega
  exact (m summaries).trans (by rw [n])

def test (a : Split) (x y : Key) : Bool :=
  acceptFace .I (readFace .I x.2 a.vi y.1 a.ui) &&
  acceptFace .O (readFace .O y.2 a.vo x.1 a.uo)

theorem test_iff {x y : Sides} (a : Split)
    (hx : (types .OI).Valid x) (hy : (types .IO).Valid y) :
    test a (key x) (key y) = true ↔ Join.closure x y a.ui a.vi a.uo a.vo := by
  rw [test,Bool.and_eq_true]
  exact and_congr (accept_face_iff a.vi a.ui hx.2 hy.1) (accept_face_iff a.vo a.uo hy.2 hx.1)

def best {X : Type} (xs : List X) (f : X → Cost) : Cost := (xs.filterMap f).min?

theorem best_iff {X : Type} {xs : List X} {f : X → Cost} {b : Nat} :
    Below (best xs f) b ↔ ∃ x ∈ xs, Below (f x) b := by
  constructor
  · rintro ⟨k,hk,le⟩
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp hk).1
    exact ⟨x,hx,k,he,le⟩
  · rintro ⟨x,hx,k,hk,le⟩
    have mem : k ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨x,hx,hk⟩
    unfold best
    cases he : (xs.filterMap f).min? with
    | none => simp [List.min?_eq_none_iff.mp he] at mem
    | some m => exact ⟨m,rfl,Nat.le_trans ((List.min?_eq_some_iff.mp he).2 _ mem) le⟩

def sumCost (x y : Cost) : Cost := x.bind fun i => y.map fun j => i+j

theorem sumCost_below {x y : Cost} {b : Nat} :
    Below (sumCost x y) b ↔ ∃ i j, Below x i ∧ Below y j ∧ i+j ≤ b := by
  cases x <;> cases y <;> simp [Below,sumCost]
  exact ⟨fun h => ⟨_,Nat.le_refl _,_,Nat.le_refl _,h⟩,by rintro ⟨i,hi,j,hj,h⟩; omega⟩

/-- The scan is given table lookups. Each sector split has its own
complement table filtered by the compatible outside angles. -/
def scan (A : Key → Cost) (B : Split → Key → Cost) : Cost :=
  best splits fun a => best keys fun x => best keys fun y =>
    if test a x y then sumCost (A x) (B a y) else none

theorem scan_iff {A : Key → Cost} {B : Split → Key → Cost} {b : Nat} :
    Below (scan A B) b ↔ ∃ a x y i j, x ∈ keys ∧ y ∈ keys ∧ test a x y = true ∧
      Below (A x) i ∧ Below (B a y) j ∧ i+j ≤ b := by
  simp only [scan,best_iff]
  constructor
  · rintro ⟨a,_,x,hx,y,hy,h⟩
    split at h
    · obtain ⟨i,j,ha,hb,le⟩ := sumCost_below.mp h
      exact ⟨a,x,y,i,j,hx,hy,by assumption,ha,hb,le⟩
    · simp [Below] at h
  · rintro ⟨a,x,y,i,j,hx,hy,ht,ha,hb,le⟩
    exact ⟨a,mem_splits _,x,hx,y,hy,by rw [ite_eq_left ht]; exact sumCost_below.mpr ⟨i,j,ha,hb,le⟩⟩

end ConvexOrthogonal.Plane.Removal
