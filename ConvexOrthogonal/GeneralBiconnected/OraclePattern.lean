import ConvexOrthogonal.GeneralBiconnected.OracleOmitted
import ConvexOrthogonal.GeneralBiconnected.CatalogBuilder

/-! §5.3, the finite scan for a rigid-node pattern. Test consistency
of the parent and frozen records, look up all prescribed corners, and
list the omitted positions by their ordinary vertex. None of these
steps accesses the incoming costs or any child table. -/

namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle Prescriptions
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q)
    {G : Plane E} {l r : Side E} {H : T.Parts} (I : T.wiring.Incidence H G l r q)

def pattern (h : T.Prepared L d q) (I : T.wiring.Incidence H G l r q) : Pattern J L d q where
  shape := T
  used := I.used
  equality := inferInstanceAs (DecidableEq T.cells)
  keep := I.keep
  make := fun s => h.generate H s (T.wiring.hidden H)

theorem member {s : T.layout.Setting} (good : I.Consistent s) :
    s ∈ (h.pattern I).settings :=
  ((h.pattern I).mem _).mpr (I.keep_of_consistent good)

theorem member_iff {s : T.layout.Setting} (nd : G.vertices.flatten.Nodup) :
    s ∈ (h.pattern I).settings ↔ I.Consistent s :=
  ((h.pattern I).mem _).trans (I.keep_iff nd)

variable [DecidableEq J] {R : Exposure J E} {eligible chosen : Finset J}

/-- The two remaining ledger checks concern the price list when it
exists and the vertex rows of the actual generated layout. -/
theorem describes (view : T.wiring.view H = R) (tags : T.wiring.Tagged q)
    (unfrozen : Wiring.Unfrozen T.bundle T.layout eligible chosen)
    (ledger : ∀ s, I.Consistent s → ((h.pattern I).make s).make.prices ≠ none →
      T.bundle.Indexed { T.layout with lensFees := ((h.pattern I).make s).make.provisional } q ∧
        ∃ pin, h.Rows H s (T.wiring.hidden H) pin) :
    (h.pattern I).Describes G l r R eligible chosen := by
  refine ⟨H,I,view,tags,unfrozen,?_⟩
  intro s ok
  exact ⟨I.keep_of_consistent ok,h.generate_registered H s _ (ledger s ok)⟩

theorem sound {F : Wire D → Region E} {P : Region E} (nd : G.vertices.flatten.Nodup)
    (checked : ∀ s, I.Consistent s → ((h.pattern I).make s).make.Linked F ∧
      ((h.pattern I).make s).make.ExpandsTo J P) : (h.pattern I).Sound F P :=
  fun _ keep => checked _ (I.consistent_of_keep nd keep)

end ConvexOrthogonal.SPQR.Mixed.Template.Prepared
