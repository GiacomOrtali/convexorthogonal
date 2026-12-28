import ConvexOrthogonal.GeneralBiconnected.OracleBlockCheck
import ConvexOrthogonal.GeneralBiconnected.RigidCandidates

/-! §§5.3 and 5.5. A single template for each mirror and subset of
additional frozen children suffices for all descendant rotations.
The two scans use only the skeleton, chain flags and these templates.
No list of full expanded embeddings occurs in the enumeration. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {R : RStep D d J}
  {H : Plane E} {q : State u v}

/-- All inputs of the record scan, before enumerating record tuples. -/
structure Kit (J : Type) (L : Ports D) (d : Direction D.tree) (q : State u v) where
  shape : Template J E
  eq : DecidableEq shape.cells
  data : shape.Prepared L d q
  front : shape.wiring.Front

namespace Kit
variable (K : Kit J L d q) [DecidableEq E] [DecidableEq J]

def pattern : Pattern J L d q :=
  let _ := K.eq
  K.data.common K.front

structure Valid (K : Kit J L d q) (R : RStep D d J) (F : Wire D → Region E)
    (eligible chosen : Finset J) : Prop where
  lists : K.data.Lists R F
  angular : let _ := K.eq; K.data.test K.front = true
  roles : K.shape.wiring.Tagged q
  unfrozen : Wiring.Unfrozen K.shape.bundle K.shape.layout eligible chosen
  split : (K.shape.bundle.keys.flatMap (fun j => (K.shape.bundle.model j).key)).Perm
    K.shape.layout.keys
  frozen : ∀ j, (K.shape.bundle.model j).locked ↔ j ∈ R.atPole ∨ j ∈ chosen

variable {K} {eligible chosen : Finset J}

theorem Valid.wired {S : RFamily D d J} (h : K.Valid R F eligible chosen)
    (mem : R ∈ S.orders) : K.pattern.Wired S F := by
  let _ := K.eq
  exact (h.lists.verified h.angular).wired mem

theorem Valid.describes (h : K.Valid R F eligible chosen) {Y : RStep.Parts J E}
    (dis : Region.Separate u v)
    (hu : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block)
    (hv : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block)
    {P : K.shape.Parts}
    (I : K.shape.wiring.Incidence P (R.expand Y).graph (R.left Y) (R.right Y) q)
    (view : K.shape.wiring.view P = R.exposure Y) :
    K.pattern.Describes (R.expand Y).graph (R.left Y) (R.right Y)
      (R.exposure Y) eligible chosen := by
  let _ := K.eq
  rw [← view]
  exact (h.lists.verified h.angular).describes I (R.expand Y).partitions hu hv dis h.roles
    h.unfrozen

end Kit

structure Scan (J : Type) (L : Ports D) (d : Direction D.tree) (q : State u v) where
  order : Bool → RStep D d J
  flag : Bool → J → Bool
  make : Bool → Finset J → Option (Kit J L d q)

namespace Scan
variable (M : Scan J L d q)

def family : RFamily D d J := ⟨[M.order false,M.order true],by simp⟩

theorem mem (b : Bool) : M.order b ∈ M.family.orders := by cases b <;> simp [family]

variable [DecidableEq E] [DecidableEq J]

def schemes : Schemes J L d q where
  eligible b := (M.order b).candidates (M.flag b) q.kind
  create b c := (M.make b c).map (fun k => k.pattern)

theorem candidates (b : Bool) :
    M.schemes.candidates b = (M.order b).candidates (M.flag b) q.kind := by
  rw [Schemes.candidates]
  split
  · rename_i h
    rw [h,RStep.candidates_ii]
  rfl

theorem distinct : M.schemes.Distinct := by
  intro b
  rw [M.candidates]
  exact RStep.candidates_nodup _ _ _

structure Checked (M : Scan J L d q) (F : Wire D → Region E) : Prop where
  flags : ∀ b, (M.order b).Flags F (M.flag b)
  valid : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Valid (M.order b) F (M.schemes.candidates b).toFinset C
  incidence : ∀ b, let R := M.order b; ∀ Y, R.Belongs Y (fun w => standard (F w)) →
    PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block →
    PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset, ∃ K, M.make b C = some K ∧
      ∃ (P : K.shape.Parts) (_ : K.shape.wiring.Incidence P (R.expand Y).graph
        (R.left Y) (R.right Y) q), K.shape.wiring.view P = R.exposure Y

variable {M}

theorem Checked.standard (h : M.Checked F) (dis : Region.Separate u v) :
    M.schemes.Standard M.family F := by
  constructor
  · intro b C hc p e
    obtain ⟨K,eq,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (h.valid b C hc K eq).wired (M.mem b)
  · intro R hr Y mem hu hv
    have one : ∃ b, M.order b = R := by
      simp only [family,List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨false,rfl⟩
      exact ⟨true,rfl⟩
    obtain ⟨b,rfl⟩ := one
    refine ⟨b,by rw [M.candidates]; exact (h.flags b).equal mem _,?_⟩
    intro C hc
    obtain ⟨K,e,_,I,view⟩ := h.incidence b Y mem hu hv C hc
    exact ⟨K.pattern,Option.map_eq_some_iff.mpr ⟨K,e,rfl⟩,
      (h.valid b C hc K e).describes dis hu hv I view⟩

end Scan
end ConvexOrthogonal.SPQR.Mixed
