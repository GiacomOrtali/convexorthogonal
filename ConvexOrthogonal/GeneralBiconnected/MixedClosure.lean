import ConvexOrthogonal.GeneralBiconnected.MixedPass

/-! §5.6 th:general-variable-embedding. Closure and global optimum,
conditional on topological coverage of the catalogues and the cuts.
The mixed rule is evaluated on one shared cache for all real darts. -/
namespace ConvexOrthogonal.SPQR.Mixed.Program
open Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D} {F : Wire D → Region E}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

noncomputable def solve (I : Program D L) (slots : Slots D.tree)
    (order : List (Direction D.tree)) (ts : List (Trial D)) : Cost :=
  let cache := I.fill slots order
  best ts fun t =>
    let rows := Instructions.read slots cache t.wire
    sparse edgeLookup (project true (Rows.read rows))

variable (I : Program D L) (slots : Slots D.tree) (ns : List N) (all : ∀ n, n ∈ ns)

variable {H : Plane E} {P : Plane E → Prop} {ts : List (Trial D)}
  {order : List (Direction D.tree)}

structure Coverage (L : Ports D) (F : Wire D → Region E) (P : Plane E → Prop) (H : Plane E) (ts : List (Trial D)) : Prop where
  darts : ts.map Trial.dart = Plane.darts H.edges
  poles : ∀ t ∈ ts, (t.root L).At H
  cuts : ∀ t ∈ ts, CoversCuts (F t.wire) P t.dart

include ns all

theorem solve_correct (family : Family H P) (valid : I.Valid F)
    (cover : Coverage L F P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = familyCost P := by
  have roots : (ts.map (Trial.root L)).map Root.dart = Plane.darts H.edges := by
    rw [List.map_map]; exact cover.darts
  have atH : ∀ o ∈ ts.map (Trial.root L), o.At H := by
    intro o ho
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ho
    exact cover.poles t ht
  rw [← close_correct family roots atH true]
  apply Table.ext
  intro b
  rw [solve,close,best_iff,best_iff]
  have same (t : Trial D) (ht : t ∈ ts) :
      project true (Rows.read (Instructions.read slots (I.fill slots order) t.wire)) =
        project true (messages P true (t.root L)) := by
    apply project_congr
    intro s hs
    change Rows.read (I.result slots order t.wire) s =
      lookup true (Item.table (complements P t.dart)) s
    have closed := (I.correct slots ok nd full ns all valid t.wire).2
    rw [closed_iff.mp closed s (hs rfl),lookup,ite_eq_left rfl,Enumeration.relax_correct]
    have eq := funext (fun z : State (L t.wire).1 (L t.wire).2 => (cover.cuts t ht).table z)
    rw [eq]
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
    rw [← same t ht]
    exact h
  · rintro ⟨o,ho,h⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ho
    rw [← same t ht] at h
    exact ⟨t,ht,h⟩

theorem solve_optimum (family : Family H P) (valid : I.Valid F)
    (cover : Coverage L F P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (k : Nat) :
    I.solve slots order ts = some k ↔
      (∃ G, P G ∧ ∃ s, G.Convex s ∧ G.cost s = k) ∧
        ∀ G, P G → ∀ s, G.Convex s → k ≤ G.cost s := by
  rw [I.solve_correct slots ns all family valid cover ok nd full,familyCost,minimum_some]
  constructor
  · exact fun ⟨h,lb⟩ => ⟨h,fun G p s q => lb _ ⟨G,p,s,q,rfl⟩⟩
  · rintro ⟨h,lb⟩
    refine ⟨h,?_⟩
    rintro _ ⟨G,p,s,q,rfl⟩
    exact lb G p s q

theorem solve_infeasible (family : Family H P) (valid : I.Valid F)
    (cover : Coverage L F P H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.solve slots order ts = none ↔ ¬∃ G, P G ∧ ∃ s, G.Convex s := by
  rw [I.solve_correct slots ns all family valid cover ok nd full,familyCost,minimum_none]
  exact not_congr ⟨fun ⟨_,G,p,s,q,_⟩ => ⟨G,p,s,q⟩,fun ⟨G,p,s,q⟩ => ⟨_,G,p,s,q,rfl⟩⟩

end ConvexOrthogonal.SPQR.Mixed.Program
