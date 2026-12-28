import ConvexOrthogonal.GeneralBiconnected.RigidEvaluation
import ConvexOrthogonal.GeneralBiconnected.StreamingCache
import ConvexOrthogonal.External.MixedOrders

/-! §5.6. Build a machine from a two-orientation skeleton description.
Only the child flags and the maps producing the template for each C
are provided at a rigid node. The same two rotations, hence the same
two sets of available children, are used for every query. -/
namespace ConvexOrthogonal.SPQR
open Mixed
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

structure Templates (J : Type) (L : Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E)) where
  flags : Bool → J → Bool
  make : ∀ q : State u v, q.ThreeCapState → Bool → Finset J → Option (Kit J L d q)

namespace Templates
variable (Z : Templates J L d u v) (m : Mirrors D d J)

def scan (q : State u v) (small : q.ThreeCapState) : Scan J L d q where
  order b := if b then m.back else m.front
  flag := Z.flags
  make := Z.make q small

theorem family (q : State u v) (h : q.ThreeCapState) : (Z.scan m q h).family = m.family := rfl

variable [DecidableEq E] [DecidableEq J]

def scripts : Scripts J L d u v := fun q h => (Z.scan m q h).schemes

structure Checked (H : Plane E) (F : Wire D → Region E) : Prop where
  poles : ∃ x y, Lens.AtPort D d.src d.dst x u ∧ Lens.AtPort D d.src d.dst y v ∧ x ≠ y
  wired : m.family.Wired H L u v
  placed : ∀ q h, (Z.scan m q h).Grounded F

theorem fits {H : Plane E} {F : Wire D → Region E} {A : Wire D → Frame E → Prop}
    (valid : Z.Checked m H F) (input : H.Input)
    (ih : ∀ j : Wire D, d.Child j.1 → Situated H L F A j)
    (q : State u v) (small : q.ThreeCapState) :
    (Scripts.rigid (Z.scripts m) q small).Fits F (m.family.region F) := by
  obtain ⟨x,y,hu,hv,ne⟩ := valid.poles
  exact (valid.placed q small).fits input ih valid.wired hu hv ne

end Templates

namespace LocalOrder
def Builder : LocalOrder J L d u v → Type 1
  | .basic _ => ULift.{1} Unit
  | .rigid _ => Templates J L d u v

variable [DecidableEq E] [DecidableEq J]

def compile (p : LocalOrder J L d u v) (z : p.Builder) : Generator J L d u v :=
  match p with
  | .basic g => .basic g
  | .rigid m => .rigid m.front.rigid (Templates.scripts z m)

def Checked (p : LocalOrder J L d u v) (z : p.Builder) (H : Plane E) (F : Wire D → Region E) : Prop :=
  match p with
  | .basic g => g.Wired
  | .rigid m => Templates.Checked z m H F

theorem aligned (p : LocalOrder J L d u v) (z : p.Builder)
    {H : Plane E} {sub : Wire D → View E}
    (valid : p.Checked z H (fun j => (sub j).region)) (input : H.Input)
    (ih : ∀ j : Wire D, d.Child j.1 →
      Situated H L (fun i => (sub i).region) (fun i => (sub i).frames) j) :
    (p.compile z).expand.Aligned H (fun i => (sub i).region) (fun i => (sub i).frames)
      (p.view sub).region (p.view sub).frames := by
  cases p with
  | basic g => exact ⟨valid,rfl,rfl⟩
  | rigid m =>
    change Templates.Checked z m H (fun j => (sub j).region) at valid
    exact ⟨valid.wired.surface ih,fun q h => Templates.fits z m valid input ih q h⟩

end LocalOrder
end ConvexOrthogonal.SPQR
