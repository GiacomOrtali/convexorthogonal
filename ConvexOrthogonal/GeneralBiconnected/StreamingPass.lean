import ConvexOrthogonal.GeneralBiconnected.StreamingCertificate
import ConvexOrthogonal.GeneralBiconnected.RigidNormalized

/-! §5.6. Two executable sweeps given the local generators.
The R instruction iterates only over the input candidates and the
small frozen tuple of the current template. The reference subroutine
within that template is still exhaustive angular enumeration. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Direction Plane Plane.Removal
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

inductive Generator (J : Type) (L : Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E))
  | basic (g : Gate D L d u v)
  | rigid (k : D.kind d.src = .R) (S : Scripts J L d u v)

abbrev Machine (J : N → Type) (D : Data N E V) (L : Ports D) :=
  ∀ i : Wire D, Generator (J i.1.src) L i.1 (L i).1 (L i).2

variable [DecidableEq E] [DecidableEq J]

namespace Generator

def expand : Generator J L d u v → Op L d u v
  | .basic g => .basic g
  | .rigid k S => .rigid k (Scripts.rigid S)

def answer (a : Generator J L d u v) (sub : Inputs L d) : Rows u v :=
  match a with
  | .basic g => g.step true sub
  | .rigid _ S => Scripts.readBack (Scripts.saved S sub)

theorem simulate (a : Generator J L d u v) (sub : Inputs L d) :
    a.answer sub = a.expand.step sub := by
  cases a with
  | basic => rfl
  | rigid k S =>
    rw [answer,Scripts.recover_price,Scripts.run,Rigid.run_eq]
    rfl

end Generator

namespace Machine
variable {K : N → Type} [∀ i, DecidableEq (K i)] (I : Machine K D L) [DecidableEq (Direction D.tree)]

def program : Program D L := fun i => (I i).expand

def rule : Rule D.tree (Message L) :=
  fun d incoming =>
    let read : Inputs L d := fun j h => Instructions.fetch (incoming j.1 h) j
    ⟨d,(I (d,false)).answer read,(I (d,true)).answer read⟩

theorem rule_eq : I.rule = I.program.rule := by
  funext d incoming
  simp only [rule,Generator.simulate,Program.rule,program]

def solve (slots : Slots D.tree) (order : List (Direction D.tree)) (ts : List (Trial D)) : Cost :=
  let cache := slots.execute I.rule (fun d => ⟨d,[],[]⟩) order
  best ts fun t =>
    let rows := Instructions.read slots cache t.wire
    sparse edgeLookup (project true (Rows.read rows))

theorem solve_eq (slots : Slots D.tree) (order : List (Direction D.tree)) (ts : List (Trial D)) :
    I.solve slots order ts = I.program.solve slots order ts := by
  rw [solve,rule_eq]
  rfl

variable {F : Wire D → Region E} {H : Plane E} {A : Wire D → Frame E → Prop}
    {ts : List (Trial D)}
    (ns : List N) (all : ∀ n, n ∈ ns) (input : Input H)
    (norm : I.program.Normalized H F A ts) (orders : Program.Orders H A ts)
include ns all input norm orders

theorem passes (root : N) (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ slots.size = (up ++ down).length ∧
      slots.size + 2 ≤ 2*ns.length ∧
      I.solve slots (up ++ down) ts = familyCost (Embeds H) := by
  obtain ⟨slots,up,down,p,u,v,a,b,h⟩ := norm.passes input ns all orders root ds nd full
  exact ⟨slots,up,down,p,u,v,a,b,(I.solve_eq ..).trans h⟩

end Machine
end ConvexOrthogonal.SPQR.Mixed
