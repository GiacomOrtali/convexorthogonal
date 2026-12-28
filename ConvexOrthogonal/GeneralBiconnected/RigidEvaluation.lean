import ConvexOrthogonal.GeneralBiconnected.RigidSelective
import ConvexOrthogonal.GeneralBiconnected.RigidScanBounds

/-! §5.3. Correctness of a scan in which the geometric cuts are
checked on canonical chains only away from the poles. Pole chains
are frozen and continue to use their original marked embeddings.
The filter is the same across all cuts of one mirror and subset. -/
namespace ConvexOrthogonal.SPQR.Mixed.Scan
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)}
  {H : Plane E} {A : Wire D → Frame E → Prop} {q : State u v}
  {M : Scan J L d q} [DecidableEq E] [DecidableEq J]

structure Grounded (M : Scan J L d q) (F : Wire D → Region E) : Prop where
  flags : ∀ b, (M.order b).Flags F (M.flag b)
  valid : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Valid (M.order b) F (M.schemes.candidates b).toFinset C
  incidence : ∀ b, let R := M.order b; ∀ Y, R.Selected Y F →
    PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block →
    PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset, ∃ K, M.make b C = some K ∧
      ∃ (P : K.shape.Parts) (_ : K.shape.wiring.Incidence P (R.expand Y).graph
        (R.left Y) (R.right Y) q), K.shape.wiring.view P = R.exposure Y

namespace Grounded

theorem small (h : M.Grounded F) (w : M.family.Wired H L u v) :
    M.schemes.SmallBatches := by
  intro b C hc p e
  obtain ⟨K,eq,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (h.valid b C hc K eq).nine (w _ (M.mem b)) hc

omit [DecidableEq J] [DecidableEq E] in
private theorem fresh_copy {G K : Plane E} {p : PartialShape G} {w : PoleSpec (Dart E)}
    (same : SameCut G K) (f : Angles.Fresh ⟨G,p⟩ w) :
    Angles.Fresh ⟨K,same.copy p⟩ w :=
  fun i hi e => f i hi ((Plane.mem_darts _ _).mpr
    (same.edges.mem_iff.mpr ((Plane.mem_darts _ _).mp e)))

theorem fits {x y : V} (h : M.Grounded F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
    (wire : M.family.Wired H L u v)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.schemes.batch.catalog.Fits F (M.family.region F) := by
  have data := (wire.surface ih).side
  have sound (i) (hi : i ∈ M.schemes.batch.list) :
      (M.schemes.batch.pattern i).Wired M.family F := by
    obtain ⟨b,C,hc,e⟩ := (M.schemes.present _).mp ⟨i,hi,rfl⟩
    obtain ⟨K,eq,hp⟩ := Option.map_eq_some_iff.mp e
    rw [← hp]
    exact (h.valid b C hc K eq).wired (M.mem b)
  constructor
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.schemes.batch.mem i s).mp m
    exact (sound _ hi s hk).1
  · rintro ⟨i,s⟩ m
    obtain ⟨hi,hk⟩ := (M.schemes.batch.mem i s).mp m
    exact (sound _ hi s hk).2.glue (sound _ hi s hk).1
  rintro ⟨G,p⟩ hi ports small
  have fu : Angles.Fresh ⟨G,p⟩ u := fresh data hu hi
  have fv : Angles.Fresh ⟨G,p⟩ v := fresh data hv hi
  change M.family.region F G p.left p.right at hi
  obtain ⟨R,hr,X,mem,rfl,l,r⟩ := hi
  have one : ∃ b, M.order b = R := by
    simp only [family,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  obtain ⟨b,rfl⟩ := one
  let R := M.order b
  obtain ⟨Y,same,norm⟩ := RStep.select mem input (fun j => ih _ (R.child j))
  obtain ⟨cut,hl,hr'⟩ := R.substitute same
  have left := l.trans hl
  have right := r.trans hr'
  let i : Item E := ⟨(R.expand Y).graph,cut.copy p⟩
  have p' : Oracle.Ports q i := by
    obtain ⟨e,⟨a,ma,ha⟩,⟨b,mb,hb⟩⟩ := ports
    exact ⟨e,⟨a,cut.order ma,ha⟩,b,cut.order mb,hb⟩
  have u' : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block := by
    rw [← right]; exact p'.2.1.spec.1
  have v' : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block := by
    rw [← left]; exact p'.2.2.spec.1
  have exposure : (R.exposure Y).Shows i :=
    ⟨congrArg Side.darts left.symm,congrArg Side.darts right.symm⟩
  let eligible := (M.schemes.candidates b).toFinset
  let chosen := (R.exposure Y).additional i eligible
  have tested := (R.exposure Y).tested exposure small eligible
  obtain ⟨K,e,_,I,view⟩ := h.incidence b Y norm u' v' chosen tested
  have desc := (h.valid b _ tested K e).describes data.separate u' v' I view
  obtain ⟨k,hk,hp⟩ := (M.schemes.present K.pattern).mpr
    ⟨b,chosen,tested,Option.map_eq_some_iff.mpr ⟨K,e,rfl⟩⟩
  rw [← hp] at desc
  have listed : (M.schemes.batch.pattern k).shape.Listed M.schemes.batch.catalog
      i.1 i.2.left i.2.right (R.exposure Y) eligible chosen := by
    unfold R at left right
    rw [← left,← right] at desc
    obtain ⟨pieces,inc,view,tag,unfrozen,valid⟩ := desc
    refine ⟨pieces,inc,view,tag,unfrozen,?_⟩
    intro s _ consistent
    obtain ⟨keep,reg⟩ := valid s consistent
    exact ⟨⟨k,s⟩,(M.schemes.batch.mem k s).mpr ⟨hk,keep⟩,
      (M.schemes.batch.pattern k).make s,rfl,reg⟩
  have a : Angles.Fresh i u := fresh_copy cut fu
  have c : Angles.Fresh i v := fresh_copy cut fv
  obtain ⟨j,hj,ready⟩ := listed.reads p' a c (different hu hv ne)
  obtain ⟨fees,prices,r,z,t,rec,words,cost⟩ := ready.cut p' small a c (fun _ hm => hm)
  refine ⟨j,hj,fees,prices,r,z,t,rec,words,?_⟩
  change _ ≤ (R.expand X).graph.cost p.shape
  rw [cut.cost]
  exact cost

end Grounded
end ConvexOrthogonal.SPQR.Mixed.Scan
