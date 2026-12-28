import ConvexOrthogonal.GeneralBiconnected.OracleBlockEntry
import ConvexOrthogonal.GeneralBiconnected.OracleBlockFilter
import ConvexOrthogonal.GeneralBiconnected.RigidStandard

/-! §5.3. Construct a common pattern for one skeleton order and one
additional frozen subset. The tuple filter and the generated entry
are independent of any selected realization of a child. Both the
forward and reverse row certificates concern these same entries. -/
namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] (h : T.Prepared L d q) (w : T.wiring.Front)
    {G : Plane E} {l r : Side E} {H : T.Parts}
    {S : RFamily D d J} {R : RStep D d J} {F : Wire D → Region E}

def common (h : T.Prepared L d q) (w : T.wiring.Front) : Pattern J L d q where
  shape := T
  used := h.rows.all
  equality := inferInstanceAs (DecidableEq T.cells)
  keep := w.check q
  make := h.uniform

theorem member_common (I : T.wiring.Incidence H G l r q) (hp : G.Partitions)
    {s : T.layout.Setting} (ok : I.Consistent s)
    (hu : PoleOrder G r.start q.portU.block) (hv : PoleOrder G l.start q.portV.block)
    (dis : Region.Separate u v) : s ∈ (h.common w).settings :=
  ((h.common w).mem _).mpr (w.check_ok I hp ok hu hv
    fun _ m n => dis _ (q.portU.block_perm.mem_iff.mp m) (q.portV.block_perm.mem_iff.mp n))

variable [DecidableEq J]

/-- Static sources and the bidirectional matching of angular rows.
The fee list occurs only in the verification of an already generated
choice, conditional on its lens offsets being available. -/
structure Verified (h : T.Prepared L d q) (w : T.wiring.Front)
    (R : RStep D d J) (F : Wire D → Region E) : Prop where
  keys : T.bundle.keys = R.order.keys
  paths : T.wiring.paths = R.order.paths
  vertices : T.wiring.vertices = R.order.rotations
  inner : T.wiring.inner = R.order.inner
  frozen : ∀ k, (T.layout.child k).family = (F (h.frozen k).wire).items
  lenses : ∀ r ∈ h.lenses, r.Valid F L
  source : ∀ s j, (h.uniform s).make.Source R F j (T.bundle.model j)
  checked : ∀ s, w.check q s → ∀ ns, (h.uniform s).make.prices = some ns →
    T.bundle.Indexed { T.layout with lensFees := ns } q ∧
    ∃ pin, h.UniformRows s pin ∧
      (T.wiring.update s (h.uniform s).prescription ns).Matched q pin

namespace Verified
variable {h w}

theorem wired (ok : h.Verified w R F) (hr : R ∈ S.orders) :
    (h.common w).Wired S F := by
  intro s keep
  refine ⟨⟨ok.frozen,ok.lenses⟩,?_⟩
  intro ns price
  obtain ⟨idx,pin,_,matched⟩ := ok.checked s keep ns price
  exact ⟨R,hr,T.bundle,T.wiring.update s (h.uniform s).prescription ns,pin,
    idx.setPorts s (h.uniform s).prescription,matched,ok.keys,ok.paths,ok.vertices,
    ok.inner,ok.source s⟩

theorem describes (verified : h.Verified w R F) {eligible chosen : Finset J}
    (I : T.wiring.Incidence H G l r q) (hp : G.Partitions)
    (hu : PoleOrder G r.start q.portU.block) (hv : PoleOrder G l.start q.portV.block)
    (dis : Region.Separate u v)
    (tags : T.wiring.Tagged q) (unfrozen : Wiring.Unfrozen T.bundle T.layout eligible chosen) :
    (h.common w).Describes G l r (T.wiring.view H) eligible chosen := by
  refine ⟨H,I,rfl,tags,unfrozen,?_⟩
  intro s ok
  have keep := ((h.common w).mem s).mp (h.member_common w I hp ok hu hv dis)
  refine ⟨keep,h.uniform_registered s I ok ?_⟩
  intro price
  have e : (h.uniform s).make.prices = some (h.uniform s).make.provisional := by
    unfold Placement.provisional
    cases t : (h.uniform s).make.prices with
    | none => contradiction
    | some => rfl
  obtain ⟨idx,pin,m,_⟩ := verified.checked _ keep _ e
  exact ⟨idx,pin,m⟩

end Verified
end ConvexOrthogonal.SPQR.Mixed.Template.Prepared
