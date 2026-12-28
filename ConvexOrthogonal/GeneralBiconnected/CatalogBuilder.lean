import ConvexOrthogonal.GeneralBiconnected.OracleTemplateEntry
import ConvexOrthogonal.GeneralBiconnected.FiniteMenu

/-! §5.3 le:compatible-R-oracle, §5.5 le:all-R-outputs.
Generate a catalogue by looping over templates and over the complete
list of frozen port tuples. Only the finite consistency check for a
tuple can reject it at this stage. No table of incoming costs is used. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {F : Wire D → Region E} {P : Region E}

structure Pattern (J : Type) (L : SPQR.Ports D) (d : Direction D.tree) (q : State u v) where
  shape : Template J E
  used : ∀ k, k ∈ shape.layout.keys
  equality : DecidableEq shape.cells
  keep : shape.layout.Setting → Bool
  make : ∀ s, shape.Entry L d q s

structure Batch (J : Type) (L : SPQR.Ports D) (d : Direction D.tree) (q : State u v) where
  I : Type
  list : List I
  pattern : I → Pattern J L d q

namespace Pattern
variable [DecidableEq E] (p : Pattern J L d q)

def settings : List p.shape.layout.Setting :=
  let _ := p.shape.eq
  (p.shape.layout.settings p.used).filter p.keep

theorem mem (s : p.shape.layout.Setting) : s ∈ p.settings ↔ p.keep s = true := by
  let _ := p.shape.eq
  exact List.mem_filter.trans (and_iff_right (Layout.mem_settings s p.used))

theorem length (h : p.shape.layout.keys.length ≤ 9) :
    p.settings.length ≤ (4^16)^9 := by
  let _ := p.shape.eq
  exact (List.length_filter_le _ _).trans ((Layout.settings_bound p.used).trans
    (Nat.pow_le_pow_right (by decide) h))

variable [DecidableEq J]

/-- Every retained tuple names the actual child regions and passes
the static expansion checks. -/
def Sound (F : Wire D → Region E) (P : Region E) :=
  ∀ s, p.keep s → (p.make s).make.Linked F ∧ (p.make s).make.ExpandsTo J P

/-- No tuples coming from a common set of angular records are lost.
The expanded vertices and walks may vary with the particular child
rotations, while the pattern and the table of available tuples do not. -/
def Describes (G : Plane E) (l r : Side E) (R : Exposure J E) (eligible chosen : Finset J) :=
  ∃ (H : p.shape.Parts) (I : p.shape.wiring.Incidence H G l r q),
    p.shape.wiring.view H = R ∧ p.shape.wiring.Tagged q ∧
    Wiring.Unfrozen p.shape.bundle p.shape.layout eligible chosen ∧
    ∀ s, I.Consistent s → p.keep s ∧ (p.make s).Registered H

end Pattern

namespace Batch
variable [DecidableEq E] (B : Batch J L d q)

abbrev Key := (i : B.I) × (B.pattern i).shape.layout.Setting

def catalog : Catalog L d q where
  J := B.Key
  choices := B.list.flatMap fun i => (B.pattern i).settings.map (Sigma.mk i)
  atIndex k := ((B.pattern k.1).make k.2).make

def engines : B.catalog.Engines := fun j =>
  @Engine.enumerate _ (B.pattern j.1).equality

theorem mem (i : B.I) (s : (B.pattern i).shape.layout.Setting) :
    (⟨i,s⟩ : B.Key) ∈ B.catalog.choices ↔ i ∈ B.list ∧ (B.pattern i).keep s := by
  change (⟨i,s⟩ : B.Key) ∈
    (B.list.flatMap fun j => (B.pattern j).settings.map (Sigma.mk j)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨t,ht,e⟩ := List.mem_map.mp h
    cases e
    exact ⟨hj,((B.pattern i).mem _).mp ht⟩
  · rintro ⟨hi,h⟩
    exact ⟨i,hi,List.mem_map.mpr ⟨s,((B.pattern i).mem _).mpr h,rfl⟩⟩

def Nine := ∀ i ∈ B.list, (B.pattern i).shape.layout.keys.length ≤ 9

theorem length (h : B.Nine) :
    B.catalog.choices.length ≤ B.list.length * ((4^16)^9) := by
  change (B.list.flatMap fun j => (B.pattern j).settings.map (Sigma.mk j)).length ≤ _
  have sub (xs : List B.I) (hs : xs ⊆ B.list) :
      (xs.flatMap fun j => (B.pattern j).settings.map (Sigma.mk j)).length ≤
        xs.length * ((4^16)^9) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ m => hs (List.mem_cons_of_mem _ m)))
        ((B.pattern i).length (h _ (hs List.mem_cons_self)))
  exact sub _ (fun _ m => m)

variable [DecidableEq J]

structure Covers (F : Wire D → Region E) (P : Region E) : Prop where
  sound : ∀ i ∈ B.list, (B.pattern i).Sound F P
  orders : ∀ G l r, P G l r → PoleOrder G r.start q.portU.block → PoleOrder G l.start q.portV.block →
    ∃ (R : Exposure J E) (eligible : Finset J), ∀ chosen ∈ MessageBounds.choices eligible,
      ∃ i ∈ B.list, (B.pattern i).Describes G l r R eligible chosen

theorem static (h : B.Covers F P) : B.catalog.Static J F P := by
  constructor
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (B.mem i s).mp m
    exact (h.sound i hi s hk).1
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (B.mem i s).mp m
    exact (h.sound i hi s hk).2
  · intro G l r g a b
    obtain ⟨R,eligible,choose⟩ := h.orders G l r g a b
    refine ⟨R,eligible,?_⟩
    intro chosen hc
    obtain ⟨i,hi,H,I,view,tag,unfrozen,valid⟩ := choose chosen hc
    refine ⟨(B.pattern i).shape,H,I,view,tag,unfrozen,?_⟩
    intro s _ consistent
    obtain ⟨keep,reg⟩ := valid s consistent
    exact ⟨⟨i,s⟩,(B.mem i s).mpr ⟨hi,keep⟩,(B.pattern i).make s,rfl,reg⟩

end Batch
end ConvexOrthogonal.SPQR.Mixed
