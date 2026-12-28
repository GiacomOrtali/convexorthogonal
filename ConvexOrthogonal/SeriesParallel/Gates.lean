import ConvexOrthogonal.SeriesParallel.PlanWitness
import ConvexOrthogonal.SeriesParallel.Schedule

/-! §4.5 le:all-tables. Local data of a normalized SP tree.
Each directed message has two views, one per choice of starting pole.
The view used at a child is specified by the skeleton incidence. -/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {D : Data N E V}

abbrev Wire (D : Data N E V) := Direction D.tree × Bool
abbrev Ports (D : Data N E V) := Wire D → PoleSpec (Dart E) × PoleSpec (Dart E)

structure PairIn (D : Data N E V) (d : Direction D.tree) where
  x : Wire D
  y : Wire D
  cx : d.Child x.1
  cy : d.Child y.1
  ne : x.1 ≠ y.1
  all : ∀ c, d.Child c → c = x.1 ∨ c = y.1

structure TripleIn (D : Data N E V) (d : Direction D.tree) where
  x : Wire D
  y : Wire D
  z : Wire D
  cx : d.Child x.1
  cy : d.Child y.1
  cz : d.Child z.1
  xy : x.1 ≠ y.1
  xz : x.1 ≠ z.1
  yz : y.1 ≠ z.1
  all : ∀ c, d.Child c → c = x.1 ∨ c = y.1 ∨ c = z.1

inductive Gate (D : Data N E V) (L : Ports D) (d : Direction D.tree) :
    PoleSpec (Dart E) → PoleSpec (Dart E) → Type where
  | edge {u v} (a : Dart E) (real : D.q a.1 = d.src)
      (hu : u.inside = [a]) (hv : v.inside = [a.twin]) : Gate D L d u v
  | series (k : D.kind d.src = .S) (p : PairIn D d)
      (sep : Region.Separate (L p.x).1 (L p.y).2) : Gate D L d (L p.x).1 (L p.y).2
  | both {u v} (k : D.kind d.src = .P) (p : PairIn D d)
      (sep : Region.Separate u v) : Gate D L d u v
  | six {u v} (k : D.kind d.src = .P) (p : TripleIn D d)
      (sep : Region.Separate u v) : Gate D L d u v

abbrev Instructions (D : Data N E V) (L : Ports D) :=
  (i : Wire D) → Gate D L i.1 (L i).1 (L i).2

abbrev Subplan {D : Data N E V} (L : Ports D) (i : Wire D) :=
  Plan E (L i).1 (L i).2

abbrev Entry {D : Data N E V} (L : Ports D) (i : Wire D) :=
  Rows (L i).1 (L i).2

namespace Gate
variable {L : Ports D} {d : Direction D.tree} {u v : PoleSpec (Dart E)}

def tree (g : Gate D L d u v) (sub : (j : Wire D) → d.Child j.1 → Subplan L j) :
    Plan E u v := by
  cases g with
  | edge a _ hu hv => exact .edge a hu hv
  | series _ p sep => exact .series (sub p.x p.cx) (sub p.y p.cy) sep
  | both _ p sep => exact .both (sub p.x p.cx) (sub p.y p.cy) sep
  | six _ p sep => exact .six (sub p.x p.cx) (sub p.y p.cy) (sub p.z p.cz) sep

variable [DecidableEq E]

def step (g : Gate D L d u v) (three : Bool)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j) : Rows u v := by
  cases g with
  | edge => exact Plan.finish three (Chain.entry (if three then 3 else 4) 0)
  | series _ p _ =>
    exact Plan.finish three (Enumeration.series (Rows.read (sub p.x p.cx)) (Rows.read (sub p.y p.cy)))
  | both _ p _ =>
    exact Plan.finish three (Parallel.bothOrders (Rows.read (sub p.x p.cx)) (Rows.read (sub p.y p.cy)))
  | six _ p _ =>
    exact Plan.finish three (Triple.sixOrders (Rows.read (sub p.x p.cx)) (Rows.read (sub p.y p.cy))
        (Rows.read (sub p.z p.cz)))

theorem step_tree (g : Gate D L d u v) (three : Bool)
    (sub : (j : Wire D) → d.Child j.1 → Subplan L j) :
    g.step three (fun i h => (sub i h).evaluate three) = (g.tree sub).evaluate three := by
  cases g <;> rfl
end Gate

namespace Instructions
variable {L : Ports D}

noncomputable def expand (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (i : Wire D) : Subplan L i :=
  (I i).tree (fun j _h => expand I ns all j)
termination_by Direction.weight ns i.1
decreasing_by exact _h.smaller ns (all _)

end Instructions
end ConvexOrthogonal.SPQR
