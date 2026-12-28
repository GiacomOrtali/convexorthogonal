import ConvexOrthogonal.GeneralBiconnected.OracleMinimum
import ConvexOrthogonal.SeriesParallel.Plan

/-! §§5.1, 5.3. Materialize the R-node response on the three-cap
domain. Incoming child rows need only satisfy the ordinary closed-table
invariant, including those evaluated from a series-parallel plan. -/
namespace ConvexOrthogonal.Oracle
open Table Plane.Removal
variable {E : Type} {u v : PoleSpec (Dart E)} {F : Region E}

structure Menu (q : State u v) where
  J : Type
  choices : List J
  atChoice : J → Arrangement q

namespace Menu
variable {q : State u v}

def Covers (m : Menu q) (F : Region E) := Oracle.Covers m.choices m.atChoice F
def Incoming (m : Menu q) := Oracle.Incoming m.choices m.atChoice

noncomputable def value [DecidableEq E] (m : Menu q) := answer m.choices m.atChoice

def empty (q : State u v) : Menu q := ⟨Empty,[],fun x => nomatch x⟩

end Menu

variable [DecidableEq E]

/-- Supply the menu only on the retained domain. -/
def extend (m : ∀ q : State u v, q.ThreeCapState → Menu q) (q : State u v) : Menu q :=
  if h : q.retain = true then m q (q.retain_iff.mp h) else Menu.empty q

noncomputable def evaluate (M : ∀ q : State u v, Menu q) : Rows u v :=
  Rows.write true (fun q => (M q).value)

variable {M : ∀ q : State u v, Menu q}

theorem size (M : ∀ q : State u v, Menu q) :
    (evaluate M).length ≤ StateCode.bound := Rows.size _ _

theorem read (q : State u v) (small : q.ThreeCapState)
    (cover : (M q).Covers F) (ok : (M q).Incoming) :
    Rows.read (evaluate M) q = lookup true (Item.table F.items) q := by
  rw [evaluate,Rows.read_write true _ _ (fun _ => small)]
  exact le_compatible_R_oracle cover ok small

theorem closed (cover : ∀ q, q.ThreeCapState → (M q).Covers F)
    (ok : ∀ q, q.ThreeCapState → (M q).Incoming) :
    Closed (Item.table F.items) (Rows.read (evaluate M)) := by
  apply closed_iff.mpr
  intro q hq
  rw [read q hq (cover q hq) (ok q hq),lookup,ite_eq_left rfl,Enumeration.relax_correct]

theorem closed_extend {m : ∀ q : State u v, q.ThreeCapState → Menu q}
    (cover : ∀ q h, (m q h).Covers F) (ok : ∀ q h, (m q h).Incoming) :
    Closed (Item.table F.items) (Rows.read (evaluate (extend m))) := by
  apply closed
  · intro q h
    rw [extend,dite_eq_left (q.retain_iff.mpr h)]
    exact cover _ _
  · intro q h
    rw [extend,dite_eq_left (q.retain_iff.mpr h)]
    exact ok _ _

namespace Child
variable {c : Child E}

theorem from_plan (p : Plan E c.u c.v) (eq : c.family = p.region.items) (nd : p.edges.Nodup) :
    Closed (Item.table c.family) (Rows.read (p.evaluate true)) := by
  rw [eq]
  exact p.closed nd

theorem from_menu (m : ∀ q : c.Request, Menu q) (eq : c.family = F.items)
    (cover : ∀ q, q.ThreeCapState → (m q).Covers F)
    (ok : ∀ q, q.ThreeCapState → (m q).Incoming) :
    Closed (Item.table c.family) (Rows.read (evaluate m)) := by
  rw [eq]
  exact closed cover ok

end Child
end ConvexOrthogonal.Oracle
