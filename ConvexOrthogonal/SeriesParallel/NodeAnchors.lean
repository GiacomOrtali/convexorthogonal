import ConvexOrthogonal.GeneralBiconnected.CutNearest
import ConvexOrthogonal.SeriesParallel.ArrayLookup
import ConvexOrthogonal.SeriesParallel.TraversalSlots

/-!
§4.5 le:all-tables, th:28. Starting from node numbers and a complete
list of directed incidences, build an anchor array in one pass. Each
write overwrites the previous incidence at the same source. The last
one at that source is a valid anchor independently of the order.
-/
namespace ConvexOrthogonal.SPQR.NodeIndex
open Meter
variable {N : Type} {T : Tree N} {ns : List N} {ds : List (Direction T)}

abbrev Anchors (T : Tree N) := Array (Option (Direction T))

variable (j : Addresses N)

def update (a : Anchors T) (d : Direction T) := j.store a d.src d
def gather (ds : List (Direction T)) : Anchors T :=
  ds.foldl (update j) (j.empty _)

private theorem covered (full : ∀ d, d ∈ ds) (ne : ds ≠ []) (i : N) :
    ∃ d ∈ ds, d.src = i := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ ne
  rcases Tree.branches (T:=T) (a:=i) d.src with e|⟨x,hx,_⟩
  · exact ⟨d,hd,e⟩
  · exact ⟨⟨i,x,T.symm hx⟩,full _,rfl⟩

private theorem writes (i : N) (a : Anchors T) (size : a.size = j.size)
    (l : List (Direction T))
    (arrives : (∃ d, j.get a i = some d ∧ d.src = i) ∨ ∃ d ∈ l, d.src = i) :
    ∃ d, j.get (l.foldl (update j) a) i = some d ∧ d.src = i := by
  induction l generalizing a with
  | nil => exact arrives.resolve_right (by simp)
  | cons d l ih =>
    rw [List.foldl_cons]
    apply ih _ (by rw [update,Addresses.size_store,size])
    by_cases eq : d.src = i
    · exact .inl ⟨d,by rw [update,← eq,j.same size],eq⟩
    rcases arrives with ⟨e,he,h⟩|⟨e,he,h⟩
    · exact .inl ⟨e,by rw [update,j.other eq,he],h⟩
    · exact .inr ⟨e,(List.mem_cons.mp he).resolve_left (fun k => eq (k ▸ h)),h⟩

theorem gather_spec (full : ∀ d, d ∈ ds) (ne : ds ≠ []) (i : N) :
    ∃ d, j.get (gather j ds) i = some d ∧ d.src = i :=
  writes j i (j.empty _) Array.size_replicate ds (.inr (covered full ne i))

private def atSource (i : N) (o : Option (Direction T))
    (h : ∃ d, o = some d ∧ d.src = i) : Direction T :=
  o.get (by obtain ⟨d,rfl,_⟩ := h; rfl)

private theorem atSource_src (i : N) (o : Option (Direction T))
    (h : ∃ d, o = some d ∧ d.src = i) : (atSource i o h).src = i := by
  obtain ⟨d,rfl,e⟩ := h
  exact e

def fromDirections (ns : List N) (j : Addresses N) (size : j.size = ns.length)
    (ds : List (Direction T)) (full : ∀ d, d ∈ ds) (ne : ds ≠ []) : NodeIndex T ns.length :=
  let a := gather j ds
  { number := j.index
    bound := fun i => size ▸ j.bound i
    distinct := j.distinct
    anchor := fun i => atSource i (j.get a i) (gather_spec j full ne i)
    source := fun i => atSource_src i _ _ }

def measured (a : Anchors T) : List (Direction T) → Run (Anchors T)
  | [] => Run.pure a
  | d :: l => (measured (update j a d) l).pay .store

def scan (ds : List (Direction T)) :=
  (measured j (j.empty _) ds).pay .allocate j.size

theorem scan_eq (ds : List (Direction T)) : (scan j ds).out = gather j ds ∧
    (scan j ds).count .allocate = j.size ∧ (scan j ds).count .store = ds.length := by
  have aux (l : List (Direction T)) (a : Anchors T) :
      (measured j a l).out = l.foldl (update j) a ∧
      (measured j a l).count .allocate = 0 ∧ (measured j a l).count .store = l.length := by
    induction l generalizing a with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons d l ih =>
      obtain ⟨e,x,y⟩ := ih (update j a d)
      simp [measured,List.foldl_cons,Run.pay,e,x,y]
  obtain ⟨e,x,y⟩ := aux ds (j.empty _)
  simp [scan,gather,Run.pay,e,x,y]

def charge (ds : List (Direction T)) :=
  (scan j ds).count .allocate + (scan j ds).count .store

theorem charge_eq (ds : List (Direction T)) : charge j ds = j.size + ds.length := by
  rw [charge,(scan_eq j ds).2.1,(scan_eq j ds).2.2]

end ConvexOrthogonal.SPQR.NodeIndex
