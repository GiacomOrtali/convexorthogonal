import ConvexOrthogonal.SeriesParallel.Coverage
import ConvexOrthogonal.SeriesParallel.TwoPass
import ConvexOrthogonal.SeriesParallel.RegionRegular

/-! §§4.5, 5.1. Execute a shared schedule, then close at real edges.
The outstanding condition for a given SP decomposition is topological:
equality of the covered families of marked rotations up to cyclic shifts.
No cost tables occur in the coverage requirement. -/
namespace ConvexOrthogonal.SPQR
open Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}

structure Trial (D : Data N E V) where
  dart : Dart E
  wire : Wire D
  destination : wire.1.dst = D.q dart.1

def Trial.root (L : Ports D) (t : Trial D) : Root E :=
  ⟨t.dart,(L t.wire).1,(L t.wire).2⟩

namespace Instructions
variable (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)

theorem trial_edges (t : Trial D) (e : E) :
    e ∈ (I.expand ns all t.wire).edges ↔ e ≠ t.dart.1 := by
  rw [(I.owns ns all t.wire).2]
  have h := t.wire.1.edge
  rw [t.destination] at h ⊢
  exact D.complement _ (D.tree.symm h) _

theorem regular (i : Wire D) : (I.expand ns all i).region.Regular :=
  Plan.regular _ (I.owns ns all i).1

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

def solve (three : Bool) (order : List (Direction D.tree)) (ts : List (Trial D)) : Cost :=
  let cache := I.run three order
  best ts fun t =>
    let rows := fetch (cache t.wire.1) t.wire
    sparse edgeLookup (project three (Rows.read rows))

variable {H : Plane E} {P : Plane E → Prop} {ts : List (Trial D)}
  {order : List (Direction D.tree)}

structure Coverage (P : Plane E → Prop) (H : Plane E) (ts : List (Trial D)) : Prop where
  darts : ts.map Trial.dart = Plane.darts H.edges
  poles : ∀ t ∈ ts, (t.root L).At H
  cuts : ∀ t ∈ ts, CoversCuts (I.expand ns all t.wire).region P t.dart

theorem solve_correct (family : Family H P) (cover : I.Coverage ns all P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) (three : Bool) :
    I.solve three order ts = familyCost P := by
  have roots : (ts.map (Trial.root L)).map Root.dart = Plane.darts H.edges := by
    rw [List.map_map]; exact cover.darts
  have atH : ∀ o ∈ ts.map (Trial.root L), o.At H := by
    intro o ho
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ho
    exact cover.poles t ht
  rw [← close_correct family roots atH three]
  apply Table.ext
  intro b
  rw [solve,close,best_iff,best_iff]
  have same (t : Trial D) (ht : t ∈ ts) :
      project three (Rows.read (fetch (I.run three order t.wire.1) t.wire)) =
        project three (messages P three (t.root L)) := by
    apply project_congr
    intro s hs
    change Rows.read (I.result three order t.wire) s =
      lookup three (Item.table (complements P t.dart)) s
    rw [computed I ns all three ok nd full,Plan.correct (I.owns ns all t.wire).1 hs]
    have eq := funext (fun z : State (L t.wire).1 (L t.wire).2 => (cover.cuts t ht).table z)
    rw [Plan.optimum,eq]
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
    rw [← same t ht]
    exact h
  · rintro ⟨o,ho,h⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ho
    rw [← same t ht] at h
    exact ⟨t,ht,h⟩

theorem solve_optimum (family : Family H P) (cover : I.Coverage ns all P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (three : Bool) (k : Nat) :
    I.solve three order ts = some k ↔
      (∃ G, P G ∧ ∃ s, G.Convex s ∧ G.cost s = k) ∧
        ∀ G, P G → ∀ s, G.Convex s → k ≤ G.cost s := by
  rw [I.solve_correct ns all family cover ok nd full,familyCost,minimum_some]
  constructor
  · exact fun ⟨h,lb⟩ => ⟨h,fun G p s q => lb _ ⟨G,p,s,q,rfl⟩⟩
  · rintro ⟨h,lb⟩
    refine ⟨h,?_⟩
    rintro _ ⟨G,p,s,q,rfl⟩
    exact lb G p s q

theorem solve_infeasible (family : Family H P) (cover : I.Coverage ns all P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (three : Bool) :
    I.solve three order ts = none ↔ ¬∃ G, P G ∧ ∃ s, G.Convex s := by
  rw [I.solve_correct ns all family cover ok nd full,familyCost,minimum_none]
  exact not_congr ⟨fun ⟨_,G,p,s,q,_⟩ => ⟨G,p,s,q⟩,fun ⟨G,p,s,q⟩ => ⟨_,G,p,s,q,rfl⟩⟩

end Instructions
end ConvexOrthogonal.SPQR
