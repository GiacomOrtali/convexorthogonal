import ConvexOrthogonal.GeneralBiconnected.RigidInstalled

/-! §5.3. From per-mirror offers and slot allocations to the
semantic template family used by the mixed program. Existence of
an allocation is only required for compatible orders and the sets
in the scan. No child value is inspected in choosing the slots. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle MessageBounds
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {u v : PoleSpec (Dart E)} {q : State u v}
  {H : Plane E} [DecidableEq J] [DecidableEq S]

namespace RStep.Batch
variable (M : R.Batch X ns all q.kind S) (C : Finset J) (small : q.ThreeCapState)

open Classical in
noncomputable def pick : Option (Kit J L d q) :=
  if p : ∃ V', M.Installed C V' then some (p.choose_spec.allocate.kit small)
  else none

theorem pick_some (p : ∃ V', M.Installed C V') : M.pick C small ≠ none := by
  rw [pick,dite_eq_left p]
  exact Option.some_ne_none _

theorem pick_sound (K : Kit J L d q) (e : M.pick C small = some K) :
    K.Supplied R X ns all C := by
  rw [pick] at e
  split at e
  next p =>
    obtain rfl := Option.some.inj e
    exact p.choose_spec.allocate.supplied small p.choose_spec.plan.plan
  contradiction

end RStep.Batch

namespace Mirrors

def chosen (m : Mirrors D d J) (b : Bool) := if b then m.back else m.front

abbrev Offers (m : Mirrors D d J) (X : Rotations B D L)
    (ns : List N) (all : ∀ n, n ∈ ns) (S : Type) :=
  ∀ (t : PairType) (b : Bool), (m.chosen b).Batch X ns all t S

variable {m : Mirrors D d J} (M : m.Offers X ns all S)

noncomputable def assemble (m : Mirrors D d J) (M : m.Offers X ns all S) :
    (LocalOrder.rigid m : LocalOrder J L d u v).Kits :=
  fun q small b C => (M q.kind b).pick C small

variable [DecidableEq E] (marks : Direction D.tree → E → Bool)

def Feasible (m : Mirrors D d J) (M : m.Offers X ns all S) (H : Plane E)
    (marks : Direction D.tree → E → Bool) (u v : PoleSpec (Dart E)) :=
  ∀ q : State u v, q.ThreeCapState → ∀ b, Scan.Compatible (m.chosen b) L q →
    ∀ C ∈ choices ((m.chosen b).candidates
      (fun j => flagAt H L marks (m.front.wire j)) q.kind).toFinset,
      ∃ V', (M q.kind b).Installed (q:=q) C V'

theorem materials (h : m.Feasible M H marks u v) :
    (LocalOrder.rigid m : LocalOrder J L d u v).Materials
      (m.assemble M) H marks X ns all := by
  intro q small
  constructor
  · intro b C _ K e
    exact (M q.kind b).pick_sound C small K e
  intro b ok C c
  rw [Scan.candidates] at c
  exact (M q.kind b).pick_some C small (h q small b ok C c)

end Mirrors

namespace Cuts
open Rotations
variable [DecidableEq E] {G : Plane (Direction D.tree)} {x : TokenAt D}
  {r : G.Removal x} (c : Cuts D H) {Y : Rotations B D c.ports}
  (z : RStar D r) (g : Labelled D G) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
  {marks : Direction D.tree → E → Bool}
  (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
  (m : Mirrors D x.1 J)
  (ih : ∀ i, Situated H c.ports (Y.regions ns all) (Y.frames ns all) i)
  (orders : ∀ i : Wire D, x.1.Child i.1 → flagAt H c.ports marks i = true →
    External.PertinentOrders (specimen (ih i)) Y ns all i)

noncomputable def offers (before : J × Bank → S)
    (slots : J → ChainCells S) (id : J → Fin 10 → S) : m.Offers Y ns all S :=
  fun t b => c.prepare z g degree edges (m.chosen b)
    (fun j => ih ((m.chosen b).wire j))
    (fun j => orders _ ((m.chosen b).child j)) t before slots id

end Cuts
end ConvexOrthogonal.SPQR
