import ConvexOrthogonal.GeneralBiconnected.InheritFrame
import ConvexOrthogonal.GeneralBiconnected.InheritWalk
import ConvexOrthogonal.GeneralBiconnected.CutOrigin
import ConvexOrthogonal.GeneralBiconnected.OracleCatalog

/-! §4 le:22. For a rigid order the two occurrences of the selected
child are obtained from the two actual skeleton walks. No table,
prior cap bound or existence of a placement enters this argument. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle PartialShape
set_option maxHeartbeats 1300000
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {b : Bool}
    {H : Plane E} {c : Cuts D H} {R : RStep D d J} {X : Parts J E}
    {F : Wire D → Region E} {A : Wire D → Frame E → Prop}
    {q : State (c.ports (d,b)).1 (c.ports (d,b)).2}
    (wire : R.Wired H c.ports (c.ports (d,b)).1 (c.ports (d,b)).2)
    (ih : ∀ j, Situated H c.ports F A (R.wire j))

include wire ih

theorem Belongs.inherits (mem : R.Belongs X F) (p : PartialShape (R.expand X).graph)
    (hl : p.left = R.left X) (hr : p.right = R.right X)
    (hs : p.HasState q) (j : J) :
    ∃ x : Item E, ∃ t : State (c.ports (R.wire j)).1 (c.ports (R.wire j)).2,
      (F (R.wire j)).items x ∧ x.2.HasState t ∧ Inherits ⟨_,p⟩ x := by
  classical
  let i : Item E := ⟨_,p⟩
  have g : (R.region F).items i := ⟨X,mem,rfl,hl,hr⟩
  have side := (wire.surface ih).side
  have fu : Angles.Fresh i (c.ports (d,b)).1 := Mixed.fresh side (c.port d b) g
  have fv : Angles.Fresh i (c.ports (d,b)).2 := Mixed.fresh side (c.port d (!b)) g
  have ports : Oracle.Ports q i := ⟨hs.1,hs.2.2.2⟩
  have hu := hs.2.2.2.1.spec.1
  have hv := hs.2.2.2.2.spec.1
  rw [hr] at hu
  rw [hl] at hv
  have atBank (w) := (mem.frame ih c.input.part wire c.all_named (c.all_named (d,b)) p hu hv w).read ports fu fv
  obtain ⟨a,ma⟩ := atBank (j,.right)
  obtain ⟨z,mz⟩ := atBank (j,.left)
  change PortRecord (c.ports (R.wire j)).1 at a
  change PortRecord (c.ports (R.wire j)).2 at z
  let k := R.role p.kind j
  let br := (X.item j).2
  have l : Occurs i br.left k.left := occurs p hl hr (j,.left)
  have r : Occurs i br.right k.right := occurs p hl hr (j,.right)
  have ins : br.Inside p k :=
    ⟨fun _ h => List.mem_flatMap.mpr ⟨j,R.order.all j,h⟩,
      fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,R.order.all j,h⟩),
      fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,R.order.all j,h⟩),
      l.measured.1,r.measured.1,l.measured.2,r.measured.2⟩
  let y := Parallel.Branch.restrict ins ma.inside mz.inside
  obtain ⟨u,v⟩ := Parallel.Branch.restrict_match ins ma.inside mz.inside ma.block mz.block
  change y.MatchesAt y.right.start a at u
  change y.MatchesAt y.left.start z at v
  let t : State (c.ports (R.wire j)).1 (c.ports (R.wire j)).2 := {
    portU := a, portV := z, kind := y.kind, L := summary y.L, R := summary y.R
    realL := ⟨y.L,y.left_ok,rfl⟩, realR := ⟨y.R,y.right_ok,rfl⟩
    balance := by rw [u.spec.2.2,v.spec.2.2]; exact y.balance }
  exact ⟨⟨_,y⟩,t,mem j,⟨rfl,rfl,rfl,u,v⟩,rfl,ins.edges,
    inner_of_subset ins.inner,segment_of_occurs l,segment_of_occurs r⟩

theorem inherits {i : Item E} {j : Direction D.tree}
    (parent : (R.region F).items i) (hs : i.2.HasState q) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ ∃ x : Item E, ∃ t : State (c.ports w).1 (c.ports w).2,
      (F w).items x ∧ x.2.HasState t ∧ Inherits i x := by
  obtain ⟨G,p⟩ := i
  change R.region F G p.left p.right at parent
  obtain ⟨X,mem,rfl,hl,hr⟩ := parent
  obtain ⟨a,e⟩ := R.all j child
  exact ⟨R.wire a,e,mem.inherits wire ih p hl hr hs a⟩

end ConvexOrthogonal.SPQR.RStep
