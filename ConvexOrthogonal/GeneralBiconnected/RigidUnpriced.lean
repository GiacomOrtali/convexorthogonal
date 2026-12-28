import ConvexOrthogonal.GeneralBiconnected.RigidReady

/-! §5.3. A lens descriptor contains no price in the geometric input.
A numerical witness is filled in only for the proof of reconstruction.
If any quote is unavailable the template has no entry in the menu.
The three lists read by the lookup are the labelled graph and its
two pole specifications. -/
namespace ConvexOrthogonal.Oracle
variable {E D K : Type}

structure LensQuery (E : Type) where
  graph : Plane E
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)

namespace LensQuery

noncomputable def price (x : LensQuery E) : Option Nat := Lens.Embedding.offset x.graph x.u x.v

noncomputable def witness (x : LensQuery E) := x.price.getD 0

theorem available {x : LensQuery E} (h : x.price ≠ none) : x.price = some x.witness := by
  unfold witness
  cases e : x.price with
  | none => exact (h e).elim
  | some _ => rfl

end LensQuery

namespace LensData

structure Raw (D E : Type) where
  cells : LensCells D
  graph : Plane E
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  gu : PoleSpec (Dart E)
  gv : PoleSpec (Dart E)
  hu : 2 ≤ u.outside.length
  hv : 2 ≤ v.outside.length
  iu : Lens.Interface u gu
  iv : Lens.Interface v gv
  du : gu.inside.length = LensCells.degree cells.U
  dv : gv.inside.length = LensCells.degree cells.V
  portU : PortRecord gu
  portV : PortRecord gv
  role : PairType

def query (x : LensData D E) : LensQuery E := ⟨x.graph,x.u,x.v⟩

namespace Raw
variable (x : Raw D E)

def query : LensQuery E := ⟨x.graph,x.u,x.v⟩

def fill (n : Nat) : LensData D E :=
  ⟨x.cells,x.graph,x.u,x.v,x.gu,x.gv,x.hu,x.hv,x.iu,x.iv,x.du,x.dv,x.portU,x.portV,x.role,n⟩

noncomputable def complete : LensData D E := x.fill x.query.witness

@[simp] theorem key : x.complete.query = x.query := rfl
@[simp] theorem fee : x.complete.fee = x.complete.query.witness := rfl

theorem ready {A : Layout D K E} {u v : PoleSpec (Dart E)} {q : State u v}
    (loc : x.cells.Located A) (ok : x.query.price ≠ none) :
    (Component.lens x.complete).Ready A q := ⟨loc,LensQuery.available ok⟩

theorem fill_irrelevant (A : Layout D K E) (s : A.Setting) (b : Bank) (n m : Nat) :
    let a : Component D K E := .lens (x.fill n)
    let c : Component D K E := .lens (x.fill m)
    a.material = c.material ∧ a.choices A s b = c.choices A s b ∧
    a.orderOf A s b = c.orderOf A s b ∧ a.inner A b = c.inner A b ∧
    a.locked = c.locked ∧ a.key = c.key ∧ a.paid = c.paid ∧ a.role A = c.role A := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Raw
end LensData

namespace Component

def requests : Component D K E → List (LensQuery E)
  | .lens x => [x.query]
  | _ => []

def Completed (m : Component D K E) := ∀ x, m = .lens x → x.fee = x.query.witness

theorem completed (x : LensData.Raw D E) :
    (Component.lens (K:=K) x.complete).Completed := by
  rintro _ e
  cases e
  exact x.fee

theorem Completed.fees_eq {m : Component D K E} (h : m.Completed) :
    m.fees = m.requests.map LensQuery.witness := by
  cases m with
  | lens x => exact congrArg (fun n => [n]) (h x rfl)
  | _ => rfl

end Component
end ConvexOrthogonal.Oracle

