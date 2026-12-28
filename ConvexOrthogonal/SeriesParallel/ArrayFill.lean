import ConvexOrthogonal.SeriesParallel.ArrayGates

/-!
§4.5 le:all-tables, th:28. Instrument the actual slot updates, using
the current array before every write. No schedule validity is needed
for the size and event bounds. A bad schedule can read empty rows but
cannot bypass the per-gate bound or grow an existing row list.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Direction Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

abbrev Cache (L : Ports D) := Array (Option (Message L))

def initial (L : Ports D) (i : Direction D.tree) : Message L := ⟨i,[],[]⟩

variable (I : Instructions D L) (s : Slots D.tree) (mode : Bool)
    (a : Cache L) (d : Direction D.tree) (ds : List (Direction D.tree))

def Valid (s : Slots D.tree) (a : Cache L) :=
  a.size = s.size ∧ ∀ i, Short (s.get (initial L) a i)

def put :=
  let step := rule I mode d (fun i _ => s.get (initial L) a i)
  (step.map (fun v => a.setIfInBounds (s.index d) (some v))).pay .store

def pass : Cache L → List (Direction D.tree) → Run (Cache L)
  | a, [] => Run.pure a
  | a, d :: ds => (put I s mode a d).bind fun b => pass b ds

def fill (order : List (Direction D.tree)) :=
  ((Run.pure (Array.replicate s.size (none : Option (Message L)))).pay .allocate s.size).bind
    fun a => pass I s mode a order

theorem put_out : (put I s mode a d).out = s.put (I.rule mode) (initial L) a d := by
  rw [put,Run.pay_out,Run.map_out,rule_out]
  rfl

theorem pass_out :
    (pass I s mode a ds).out = ds.foldl (s.put (I.rule mode) (initial L)) a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => rw [pass,Run.bind_out,put_out,ih,List.foldl_cons]

theorem fill_out : (fill I s mode ds).out = I.fill s mode ds := by
  rw [fill,Run.bind_out,pass_out]
  rfl

omit [DecidableEq E] [DecidableEq (Direction D.tree)] in
theorem initial_ok : Valid s (Array.replicate s.size (none : Option (Message L))) := by
  refine ⟨Array.size_replicate,?_⟩
  intro i
  have eq : s.get (initial L) (Array.replicate s.size none) i = initial L i := by
    simp [Slots.get,s.bound]
  rw [eq]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def updateLimit := gateLimit + gateLimit + 1

variable {a}

theorem put_bound (h : Valid s a) :
    Valid s (put I s mode a d).out ∧ (put I s mode a d).Limited updateLimit := by
  constructor
  · rw [put_out]
    constructor
    · rw [Slots.put,Array.size_setIfInBounds,h.1]
    intro i
    rw [s.get_put _ _ h.1,write]
    split
    · rw [← rule_out]
      exact rule_size ..
    · exact h.2 _
  · exact ((rule_bound _ _ (fun j _ => h.2 j)).map _).pay .store

theorem pass_bound (h : Valid s a) :
    Valid s (pass I s mode a ds).out ∧
      (pass I s mode a ds).Limited (ds.length * updateLimit) := by
  induction ds generalizing a with
  | nil => exact ⟨h,(Run.free _).weaken (Nat.zero_le _)⟩
  | cons d ds ih =>
    obtain ⟨valid,cost⟩ := put_bound I s mode d h
    obtain ⟨next,rest⟩ := ih valid
    rw [pass,List.length_cons,Nat.succ_mul,Nat.add_comm _ updateLimit]
    exact ⟨next,cost.bind rest⟩

theorem fill_bound :
    Valid s (fill I s mode ds).out ∧
      (fill I s mode ds).Limited (s.size + ds.length * updateLimit) := by
  obtain ⟨valid,cost⟩ := pass_bound I s mode ds (initial_ok s)
  unfold fill
  refine ⟨valid,?_⟩
  apply Run.Limited.bind
  · exact ((Run.free _).pay .allocate _).weaken (by omega)
  · exact cost

end ConvexOrthogonal.SPQR.Meter
