import ConvexOrthogonal.GeneralBiconnected.RigidIncidence

/-! §§5.3 and 5.5. A static scan has one checked template per mirror
and subset, independently of the rotations chosen in child regions.
An entire mirror can be omitted if the prescribed parent blocks do
not even split into the indicated sets of darts. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {R : RStep D d J}
  {H : Plane E} {A : Wire D → Frame E → Prop} {q : State u v}
  {M : Scan J L d q} [DecidableEq E] [DecidableEq J]

namespace Scan

def Compatible (R : RStep D d J) (L : Ports D) (q : State u v) :=
  ∃ block : J × Bank → List (Dart E),
    (∀ x, (block x).Perm (R.spec L x).inside) ∧
    R.order.first.flatMap block = q.portU.block ∧
    R.order.second.flatMap block = q.portV.block

structure Static (M : Scan J L d q) (F : Wire D → Region E) : Prop where
  flags : ∀ b, (M.order b).Flags F (M.flag b)
  valid : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Valid (M.order b) F (M.schemes.candidates b).toFinset C
  templates : ∀ b, Compatible (M.order b) L q →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset,
      ∃ K, M.make b C = some K ∧ K.ChainPorts (M.order b)

namespace Static
variable (h : M.Static F) (wire : M.family.Wired H L u v)
include h wire

theorem small : M.schemes.SmallBatches := by
  intro b C hc p e
  obtain ⟨K,eq,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (h.valid b C hc K eq).nine (wire _ (M.mem b)) hc

theorem trials (sub : Inputs L d) :
    (M.schemes.batch.catalog.book sub).trials ≤
      (M.schemes.count false + M.schemes.count true) * Batch.factor :=
  M.schemes.trials M.distinct (h.small wire) sub

variable (input : H.Input) (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
  (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
include input ih poles uv

theorem grounded : M.Grounded F := by
  refine ⟨h.flags,h.valid,?_⟩
  intro b R Y sel hu hv C hc
  have data := fun j => ih _ (R.child j)
  obtain ⟨a,c,_⟩ := RStep.Selected.rows hu hv
  obtain ⟨K,eq,chains⟩ := h.templates b ⟨_,sel.block data,a,c⟩ C hc
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1
  rw [M.candidates,(h.flags b).selected sel] at sub
  exact ⟨K,eq,(h.valid b C hc K eq).incidence sel data input (wire _ (M.mem b))
    poles uv hu hv sub chains⟩

theorem fits {x y : V}
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.schemes.batch.catalog.Fits F (M.family.region F) :=
  (h.grounded wire input ih poles uv).fits input ih wire hu hv ne

theorem lookup {x y : V} {sub : Inputs L d}
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (ok : CorrectIn F sub) (small : q.ThreeCapState) :
    (M.schemes.batch.catalog.book sub).value =
      Plane.Removal.lookup true (Item.table (M.family.region F).items) q := by
  have cover := h.fits wire input ih poles uv hu hv ne
  exact le_compatible_R_oracle (Catalog.covers cover ok) (Catalog.incoming cover ok) small

end Static
end Scan

theorem Scripts.static_located [DecidableEq (Direction D.tree)] {W : Plane (Direction D.tree)}
    (S : ∀ q : State u v, q.ThreeCapState → Scan J L d q)
    (h : ∀ q small, (S q small).Static F)
    (w : ∀ q small, (S q small).family.Wired H L u v)
    (p : W.Partitions) (m : ∀ q small, q.kind ≠ .II → (S q small).Incident W) :
    Scripts.Located (fun q small => (S q small).schemes) W :=
  ⟨fun _ _ => Scan.distinct _,fun q small => (h q small).small (w q small),
    fun q small ne b => (m q small ne).onSide p b⟩

end ConvexOrthogonal.SPQR.Mixed

