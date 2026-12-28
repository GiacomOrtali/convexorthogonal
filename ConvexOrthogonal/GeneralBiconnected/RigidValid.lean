import ConvexOrthogonal.GeneralBiconnected.RigidLedger

/-! §5.3. Static sufficient conditions for creating a kit. The
geometric tests are independent of any flow and any assigned bend
words. Assignment of a lens to an exterior bank is checked by its
role, the incidences of the exposed walks and the non-chain flag. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {H : Plane E}
  {A : Wire D → Frame E → Prop} {u v : PoleSpec (Dart E)} {q : State u v}
  {K : Kit J L d q} {chosen : Finset J} {flag : J → Bool} {M : Scan J L d q}

namespace Kit
variable [DecidableEq E] [DecidableEq J]

structure Assembly (K : Kit J L d q) (R : RStep D d J)
    (F : Wire D → Region E) (chosen : Finset J) : Prop where
  data : K.data.Sources R F
  chains : K.ChainPorts R
  angular : let _ := K.eq; K.data.test K.front = true
  frozen : ∀ j, (K.shape.bundle.model j).locked ↔ j ∈ R.atPole ∨ j ∈ chosen

namespace Assembly
variable (h : K.Assembly R F chosen) (flags : R.Flags F flag)
include h flags

theorem unfrozen :
    Wiring.Unfrozen K.shape.bundle K.shape.layout (R.candidates flag q.kind).toFinset chosen := by
  intro j x e mixed
  have src := h.data.source j
  rw [e] at src
  obtain ⟨r,m,eq,_⟩ := src
  obtain ⟨nc,l,s,g⟩ := h.data.model r m
  rw [eq] at g
  have positive := (flags j _ _ _ g).mpr nc
  have no : ¬ (j ∈ R.atPole ∨ j ∈ chosen) := fun hit => by
    have := (h.frozen j).mpr hit
    rw [e] at this
    contradiction
  obtain ⟨away,no⟩ := not_or.mp no
  obtain ⟨b,mem⟩ := h.data.roles.outside (h.data.all j) mixed
  have hit : (j,b) ∈ R.order.exterior q.kind := by
    rw [h.data.paths] at mem
    cases t : q.kind <;> rw [t] at mem <;> exact mem
  rw [RStep.candidates,List.mem_toFinset,List.mem_filter,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨⟨R.order.all _,⟨positive,away⟩,List.mem_map.mpr ⟨_,hit,rfl⟩⟩,no⟩

theorem valid (input : H.Input) (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    K.Valid R F (R.candidates flag q.kind).toFinset chosen :=
  ⟨h.data.lists ih input,h.angular,h.data.roles,h.unfrozen flags,h.data.split,h.frozen⟩

end Assembly
end Kit

namespace Scan
variable [DecidableEq E] [DecidableEq J]

structure Assembled (M : Scan J L d q) (F : Wire D → Region E) : Prop where
  flags : ∀ b, (M.order b).Flags F (M.flag b)
  kits : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Assembly (M.order b) F C
  templates : ∀ b, Compatible (M.order b) L q →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset, M.make b C ≠ none

theorem Assembled.static (h : M.Assembled F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) : M.Static F := by
  refine ⟨h.flags,?_,?_⟩
  · intro b C hc K e
    rw [M.candidates]
    exact (h.kits b C hc K e).valid (h.flags b) input ih
  intro b possible C hc
  obtain ⟨K,e⟩ := Option.ne_none_iff_exists'.mp (h.templates b possible C hc)
  exact ⟨K,e,(h.kits b C hc K e).chains⟩

end Scan
end ConvexOrthogonal.SPQR.Mixed

