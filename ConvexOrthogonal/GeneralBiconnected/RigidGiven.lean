import ConvexOrthogonal.GeneralBiconnected.RigidSelection

/-! §5.3. Keep the actual names supplied by a physical vertex
allocation. This variant does not use a choice of an allocation
and preserves the board, the two open walks and the paid pairs by
definitional equality. -/
namespace ConvexOrthogonal.SPQR.Mirrors
open Mixed Oracle MessageBounds
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {m : Mirrors D d J} {u v : PoleSpec (Dart E)}
  {H : Plane E} [DecidableEq J] [DecidableEq S] (M : m.Offers X ns all S)

abbrev Plans (u v : PoleSpec (Dart E)) :=
  ∀ (q : State u v), q.ThreeCapState → ∀ (b : Bool) (C : Finset J),
    Option { a : RStep.Slots S // (M q.kind b).Installed (q:=q) C a }

variable (P : Plans M u v)

noncomputable def fromSlots : (LocalOrder.rigid m : LocalOrder J L d u v).Kits :=
  fun q small b C => (P q small b C).map (fun p => p.2.allocate.kit small)

theorem slots_of_entry {q : State u v} {h : q.ThreeCapState} {b : Bool} {C : Finset J}
    {K : Kit J L d q} (e : fromSlots M P q h b C = some K) :
    ∃ a : { s : RStep.Slots S // (M q.kind b).Installed (q:=q) C s },
      P q h b C = some a ∧ K = a.2.allocate.kit h := by
  obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨a,p,rfl⟩

variable [DecidableEq E] (marks : Direction D.tree → E → Bool)

theorem materials_of_slots (h : ∀ q : State u v, ∀ small : q.ThreeCapState,
    ∀ b, Scan.Compatible (m.chosen b) L q →
    ∀ C ∈ choices ((m.chosen b).candidates
      (fun j => flagAt H L marks (m.front.wire j)) q.kind).toFinset,
      P q small b C ≠ none) :
    (LocalOrder.rigid m : LocalOrder J L d u v).Materials
      (fromSlots M P) H marks X ns all := by
  intro q small
  constructor
  · intro b C _ K e
    obtain ⟨a,_,rfl⟩ := slots_of_entry M P (q:=q) (h:=small) (b:=b) (C:=C) (K:=K) e
    exact a.2.allocate.supplied small a.2.plan.plan
  intro b ok C c e
  rw [Scan.candidates] at c
  exact h q small b ok C c (Option.map_eq_none_iff.mp e)

end ConvexOrthogonal.SPQR.Mirrors
