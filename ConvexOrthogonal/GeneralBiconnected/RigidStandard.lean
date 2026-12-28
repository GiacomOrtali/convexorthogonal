import ConvexOrthogonal.GeneralBiconnected.RigidChains
import ConvexOrthogonal.GeneralBiconnected.RigidSchemes

/-! §5.3. Catalog coverage using standard representatives of chain
children. The incoming tables, the decomposition and the comparison
of optima continue to use the original regions. The list checks are
performed after changing only the representatives of the chains. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
  {H : Plane E} {A : Wire D → Frame E → Prop}
  {S : RFamily D d J} {M : Schemes J L d q} [DecidableEq J] [DecidableEq E]

structure Schemes.Standard (M : Schemes J L d q) (S : RFamily D d J)
    (F : Wire D → Region E) : Prop where
  wire : ∀ b C, C ∈ MessageBounds.choices (M.candidates b).toFinset →
    ∀ p, M.create b C = some p → p.Wired S F
  orders : ∀ R ∈ S.orders, ∀ Y, R.Belongs Y (fun w => standard (F w)) →
    PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block →
    PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block →
    ∃ b, (M.candidates b).toFinset = R.eligible Y q.kind ∧
      ∀ C ∈ MessageBounds.choices (M.candidates b).toFinset,
        ∃ p, M.create b C = some p ∧ p.Describes (R.expand Y).graph (R.left Y)
          (R.right Y) (R.exposure Y) (M.candidates b).toFinset C

namespace Schemes.Standard

omit [DecidableEq J] [DecidableEq E] in
private theorem fresh_copy {G K : Plane E} {p : PartialShape G} {w : PoleSpec (Dart E)}
    (same : SameCut G K) (f : Angles.Fresh ⟨G,p⟩ w) :
    Angles.Fresh ⟨K,same.copy p⟩ w :=
  fun i hi e => f i hi ((Plane.mem_darts _ _).mpr
    (same.edges.mem_iff.mpr ((Plane.mem_darts _ _).mp e)))

omit [DecidableEq J] [DecidableEq E] in
private theorem cut_copy {G K : Plane E} {p : PartialShape G} {C T : Type}
    {B : Oracle.Layout C T E} (same : SameCut G K) (cut : B.CutOf ⟨K,same.copy p⟩) :
    B.CutOf ⟨G,p⟩ := by
  obtain ⟨r,z,t,rec,words,cost⟩ := cut
  refine ⟨r,z,t,rec,words,?_⟩
  change _ ≤ G.cost p.shape
  rw [same.cost]
  exact cost

theorem fits {x y : V} (h : M.Standard S F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
    (data : SideData D d u v (S.region F))
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.batch.catalog.Fits F (S.region F) := by
  have sound (i) (hi : i ∈ M.batch.list) : (M.batch.pattern i).Wired S F := by
    obtain ⟨b,C,hc,e⟩ := (M.present _).mp ⟨i,hi,rfl⟩
    exact h.wire b C hc _ e
  constructor
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.batch.mem i s).mp m
    exact (sound _ hi s hk).1
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.batch.mem i s).mp m
    exact (sound _ hi s hk).2.glue (sound _ hi s hk).1
  rintro ⟨G,p⟩ hi ports small
  have fu : Angles.Fresh ⟨G,p⟩ u := fresh data hu hi
  have fv : Angles.Fresh ⟨G,p⟩ v := fresh data hv hi
  change S.region F G p.left p.right at hi
  obtain ⟨R,hr,X,mem,rfl,l,r⟩ := hi
  obtain ⟨Y,same,norm⟩ := RStep.standardize mem input (fun j => ih _ (R.child j))
  obtain ⟨cut,hl,hr'⟩ := R.substitute same
  have left := l.trans hl
  have right := r.trans hr'
  let i : Item E := ⟨(R.expand Y).graph,cut.copy p⟩
  have p' : Oracle.Ports q i := by
    obtain ⟨e,⟨a,ma,ha⟩,⟨b,mb,hb⟩⟩ := ports
    exact ⟨e,⟨a,cut.order ma,ha⟩,b,cut.order mb,hb⟩
  have exposure : (R.exposure Y).Shows i :=
    ⟨congrArg Side.darts left.symm,congrArg Side.darts right.symm⟩
  obtain ⟨b,_,all⟩ := h.orders R hr Y norm
    (by rw [← right]; exact p'.2.1.spec.1) (by rw [← left]; exact p'.2.2.spec.1)
  have tested := (R.exposure Y).tested exposure small (M.candidates b).toFinset
  obtain ⟨t,e,desc⟩ := all _ tested
  obtain ⟨k,hk,rfl⟩ := (M.present t).mpr ⟨b,_,tested,e⟩
  have listed : (M.batch.pattern k).shape.Listed M.batch.catalog i.1 i.2.left i.2.right
      (R.exposure Y) (M.candidates b).toFinset
      ((R.exposure Y).additional i (M.candidates b).toFinset) := by
    rw [← left,← right] at desc
    obtain ⟨pieces,inc,view,tag,unfrozen,valid⟩ := desc
    refine ⟨pieces,inc,view,tag,unfrozen,?_⟩
    intro s _ consistent
    obtain ⟨keep,reg⟩ := valid s consistent
    exact ⟨⟨k,s⟩,(M.batch.mem k s).mpr ⟨hk,keep⟩,(M.batch.pattern k).make s,rfl,reg⟩
  have a : Angles.Fresh i u := fresh_copy cut fu
  have c : Angles.Fresh i v := fresh_copy cut fv
  obtain ⟨j,hj,ready⟩ := listed.reads p' a c (different hu hv ne)
  obtain ⟨fees,prices,answer⟩ := ready.cut p' small a c (fun _ hm => hm)
  exact ⟨j,hj,fees,prices,cut_copy cut answer⟩

theorem optimum {x y : V} (h : M.Standard S F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
    (data : SideData D d u v (S.region F))
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) {sub : Inputs L d} (ok : CorrectIn F sub) (small : q.ThreeCapState) :
    (M.batch.catalog.book sub).value = Plane.Removal.lookup true
      (Item.table (S.region F).items) q := by
  have hfit := h.fits input ih data hu hv ne
  exact le_compatible_R_oracle (Catalog.covers hfit ok) (Catalog.incoming hfit ok) small

end Schemes.Standard
end ConvexOrthogonal.SPQR.Mixed
