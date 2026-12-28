import ConvexOrthogonal.GeneralBiconnected.RigidCatalog
import ConvexOrthogonal.GeneralBiconnected.PatternList

/-! §§5.3 and 5.5. The generated list for the two mirrors.
A candidate for a mirror is a subset of its eligible exterior
edges. If the pattern constructor covers the marked incidences
for that subset and each surviving entry is wired on an input
order, enumeration suffices for the oracle in both directions. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
  {S : RFamily D d J} {M : Schemes J L d q} [DecidableEq J] [DecidableEq E]

def Pattern.Wired (p : Pattern J L d q) (S : RFamily D d J) (F : Wire D → Region E) :=
  ∀ s, p.keep s → (p.make s).make.Linked F ∧ (p.make s).make.Wired S F

structure Schemes.Rotations (M : Schemes J L d q) (S : RFamily D d J)
    (F : Wire D → Region E) : Prop where
  wire : ∀ b C, C ∈ MessageBounds.choices (M.candidates b).toFinset →
    ∀ p, M.create b C = some p → p.Wired S F
  orders : ∀ R ∈ S.orders, ∀ X, R.Belongs X F →
    PoleOrder (R.expand X).graph (R.right X).start q.portU.block →
    PoleOrder (R.expand X).graph (R.left X).start q.portV.block →
    ∃ b, (M.candidates b).toFinset = R.eligible X q.kind ∧
      ∀ C ∈ MessageBounds.choices (M.candidates b).toFinset,
        ∃ p, M.create b C = some p ∧ p.Describes (R.expand X).graph (R.left X)
          (R.right X) (R.exposure X) (M.candidates b).toFinset C

theorem Schemes.Rotations.catalog (h : M.Rotations S F) : M.batch.catalog.Rotations S F := by
  have sound (i) (hi : i ∈ M.batch.list) : (M.batch.pattern i).Wired S F := by
    obtain ⟨b,C,hc,e⟩ := (M.present _).mp ⟨i,hi,rfl⟩
    exact h.wire b C hc _ e
  constructor
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.batch.mem i s).mp m
    exact (sound _ hi s hk).1
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.batch.mem i s).mp m
    exact (sound _ hi s hk).2
  · intro R hr X mem ordU ordV C hc
    obtain ⟨b,eq,all⟩ := h.orders R hr X mem ordU ordV
    rw [← eq] at hc ⊢
    obtain ⟨p,e,desc⟩ := all C hc
    obtain ⟨i,hi,rfl⟩ := (M.present p).mpr ⟨b,C,hc,e⟩
    obtain ⟨H,I,view,tag,unfrozen,valid⟩ := desc
    refine ⟨(M.batch.pattern i).shape,H,I,view,tag,unfrozen,?_⟩
    intro s _ consistent
    obtain ⟨keep,reg⟩ := valid s consistent
    exact ⟨⟨i,s⟩,(M.batch.mem i s).mpr ⟨hi,keep⟩,(M.batch.pattern i).make s,rfl,reg⟩

theorem Schemes.Rotations.optimum {x y : V} (h : M.Rotations S F)
    (data : SideData D d u v (S.region F))
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) {sub : Inputs L d} (ok : CorrectIn F sub) (small : q.ThreeCapState) :
    (M.batch.catalog.book sub).value = Plane.Removal.lookup true
      (Item.table (S.region F).items) q := by
  have hfit := h.catalog.fits data hu hv ne
  exact le_compatible_R_oracle (Catalog.covers hfit ok) (Catalog.incoming hfit ok) small

end ConvexOrthogonal.SPQR.Mixed
