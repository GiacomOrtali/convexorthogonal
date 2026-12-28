import ConvexOrthogonal.SeriesParallel.ArrayEnumeration

/-!
§4.1 le:20, §4.5 le:all-tables. Sum the event counters. Assign each
request for a complete state enumeration the uniform bound on the
record, word and balance tests and duplicate elimination. The strings
generated at each pole have length at most four, over at most four
letters, and the summaries use a fixed list of words of length ≤ 9.
-/
namespace ConvexOrthogonal.SPQR.Meter

def events : List Event :=
  [.offer,.compare,.add,.test,.sector,.dominate,.keep,.query,.probe,.row,.fetch,
   .store,.allocate,.enumerate,.product,.active]

theorem complete (e : Event) : e ∈ events := by cases e <;> decide
theorem unique : events.Nodup := by decide

variable {A : Type} {x : Run A} {k : Nat}

def Run.total (x : Run A) := (events.map x.count).sum

theorem Run.Limited.total (h : x.Limited k) : x.total ≤ events.length*k := by
  have aux (l : List Event) : (l.map x.count).sum ≤ l.length*k := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (h e)
  exact aux _

def generateLimit := events.length * EnumerationCost.limit

theorem generate_cost {D : Type} [DecidableEq D] (u v : PoleSpec D) :
    (EnumerationCost.generate u v).out = Enumeration.all u v ∧
    (EnumerationCost.generate u v).total ≤ generateLimit :=
  ⟨EnumerationCost.generate_out _ _,(EnumerationCost.generate_bound _ _).total⟩

def Run.charge (x : Run A) := x.total + generateLimit * x.count .enumerate

theorem Run.Limited.charge (h : x.Limited k) :
    x.charge ≤ (events.length + generateLimit) * k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add h.total (Nat.mul_le_mul_left _ (h .enumerate))

theorem input_degree {E : Type} {H : Plane E} {u : PoleSpec (Dart E)}
    (p : u.OnGraph H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    u.inside.length + u.outside.length ≤ 4 := by
  obtain ⟨l,m,e⟩ := p
  rw [← List.length_append,e.length_eq]
  exact deg l m

end ConvexOrthogonal.SPQR.Meter
