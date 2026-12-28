import ConvexOrthogonal.GeneralBiconnected.OracleAngles
import ConvexOrthogonal.GeneralBiconnected.OracleException

/-! §5.3, the cut direction for a choice of frozen records. For each
non-frozen block only incidence lists are given. For a frozen child
both records are read from the parent, including the exterior sectors.
A prescribed entering angle is taken by dart name from one of these
records or from a parent record. -/

namespace ConvexOrthogonal.Oracle
open Seam PartialShape Angles
variable {J D K E : Type} {G : Plane E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

namespace Component
variable {m : Component D K E} {c : Parallel.Branch G}

/-- A record is selected only at the two ends of a frozen child.
A frame for the others specifies the placement of the raw block. -/
def Recorded (m : Component D K E) (A : Layout D K E) (c : Parallel.Branch G)
    (i : Item E) (q : State u v) : Prop :=
  match m with
  | .frozen k => Read i c.U (A.child k).portU ∧ Read i c.V (A.child k).portV
  | .chain x => Frame i q c.U x.u ∧ Frame i q c.V x.v
  | .lens x => Frame i q c.U x.u ∧ Frame i q c.V x.v

private theorem single {p : PoleSpec (Dart E)} {b : Series.Branch G} {a : PortRecord p}
    (h : Read i b a) {d} (one : p.inside = [d]) (r : PortRecord p) :
    r.block = b.darts ∧ r.insideSectors = i.2.angles b.tail := by
  have ra := r.block_perm
  have aa := a.block_perm
  rw [one,List.perm_singleton] at ra aa
  exact ⟨ra.trans (aa.symm.trans h.block),by
    rw [← h.inside,PortRecord.insideSectors,PortRecord.insideSectors,ra,aa]
    rfl⟩

theorem Recorded.marks (h : m.Recorded A c i q) (ports : Ports q i)
    (fu : Fresh i u) (fv : Fresh i v) : m.marked A c i := by
  cases m with
  | frozen => exact ⟨h.1.block,h.2.block,h.1.inside,h.2.inside⟩
  | chain x =>
    obtain ⟨a,ha⟩ := h.1.read ports fu fv
    obtain ⟨b,hb⟩ := h.2.read ports fu fv
    have hu := single ha x.ports.1 x.portU
    have hv := single hb x.ports.2 x.portV
    exact ⟨hu.1,hv.1,hu.2,hv.2⟩
  | lens x =>
    obtain ⟨a,ha⟩ := h.1.read ports fu fv
    obtain ⟨b,hb⟩ := h.2.read ports fu fv
    refine ⟨x.iu.complete a x.portU,x.iv.complete b x.portV,⟨ha.block,hb.block,?_,?_⟩,
      x.iu.aligned _ _,x.iv.aligned _ _⟩
    · rw [x.iu.inside x.hu _ x.portU,← x.iu.inside x.hu a x.portU,ha.inside]
    · rw [x.iv.inside x.hv _ x.portV,← x.iv.inside x.hv b x.portV,hb.inside]

theorem Recorded.frozen (h : m.Recorded A c i q) {k : K} (eq : m = .frozen k) :
    Angles.Trace i (A.child k).portU ∧ Angles.Trace i (A.child k).portV := by
  subst m
  exact ⟨h.1.trace,h.2.trace⟩

end Component

namespace Wiring
variable {P : Pieces B A}

def Records (P : Pieces B A) (i : Item E) (q : State u v) :=
  ∀ j, (B.model j).Recorded A (P j).branch i q

theorem Records.marks (h : Records P i q) (ports : Ports q i)
    (fu : Fresh i u) (fv : Fresh i v) : Marks P i :=
  fun j => (h j).marks ports fu fv

theorem Records.frozen (h : Records P i q) (idx : B.Indexed A q) (rows : A.Indexed q)
    (k : K) : Angles.Trace i (A.child k).portU ∧ Angles.Trace i (A.child k).portV := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (idx.frozen.mem_iff.mpr (rows.all k))
  have eq : B.model j = .frozen k := by
    cases e : B.model j <;> simp [e,Component.key] at hj ⊢
    exact hj.symm
  exact (h j).frozen eq

def Names (A : Layout D K E) (q : State u v) (d : Dart E) (n : Nat) :=
  Before q.portU d n ∨ Before q.portV d n ∨
    ∃ k, Before (A.child k).portU d n ∨ Before (A.child k).portV d n

/-- A local static lookup. Entering angles between blocks are free
or read from a complete record. Their raw identity is the first dart
of the block, before any gadget substitution. -/
def Prescribed (W : Wiring B A) (P : Pieces B A) (q : State u v) :=
  ∀ x ∈ W.joins, A.prescription (B.before x) = .free ∨
    ∃ t, A.prescription (B.before x) = .prescribed t ∧
      Names A q (Pieces.route P x).start (sectorSize t).toNat

theorem Split.joint (split : W.Split P i) {x} (hx : x ∈ W.joins) :
    (Pieces.route P x).start ∈ i.2.right.rest ++ i.2.left.rest ++ i.1.inner.flatten := by
  have one {xs} (h : x ∈ xs) : (Pieces.route P x).start ∈ Pieces.walk P xs :=
    List.mem_flatMap.mpr ⟨x,h,List.mem_cons_self⟩
  rcases List.mem_append.mp hx with path | face
  · apply List.mem_append_left
    rcases List.mem_append.mp path with a | b
    · have eq := split.right
      simp only [Pieces.walk,List.flatMap_cons,Side.darts,List.cons_append,List.cons.injEq] at eq
      apply List.mem_append_left
      rw [← eq.2]
      exact List.mem_append_right _ (one a)
    · have eq := split.left
      simp only [Pieces.walk,List.flatMap_cons,Side.darts,List.cons_append,List.cons.injEq] at eq
      apply List.mem_append_right
      rw [← eq.2]
      exact List.mem_append_right _ (one b)
  · obtain ⟨xs,hxs,m⟩ := List.mem_flatten.mp face
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_,split.inner.mem_iff.mp
      (List.mem_append_left _ (List.mem_map_of_mem hxs)),one m⟩)

private theorem sector_eq {s t : Option Letter} (h : (sectorSize s).toNat = (sectorSize t).toNat) :
    s = t := by
  revert h
  match s,t with
  | none,none | none,some .T | none,some .F
  | some .T,none | some .T,some .T | some .T,some .F
  | some .F,none | some .F,some .T | some .F,some .F => decide

theorem Split.compatible (split : W.Split P i) (ports : Ports q i)
    (idx : B.Indexed A q) (rows : A.Indexed q) (fu : Fresh i u) (fv : Fresh i v)
    (records : Records P i q) (prescribed : W.Prescribed P q) :
    ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (Pieces.join P i x) := by
  intro x hx
  rcases prescribed _ hx with src | ⟨t,src,seen⟩
  · rw [src]; trivial
  rw [src]
  let d := (Pieces.route P x).start
  have h := split.joint hx
  obtain ⟨nr,nl⟩ := (Seam.separate i.2.partition i.2.cut).2 _ h
  have hm : d ∈ Plane.darts i.1.edges := by
    apply i.2.partition.walks.mem_iff.mp
    rw [List.flatten_cons,i.2.cut]
    simp only [Side.darts,List.mem_append,List.mem_cons,d] at h ⊢
    grind
  have eq : i.2.angle d = sectorSize (i.2.shape.sector d) := by
    rcases List.mem_append.mp h with path | face
    · exact (List.mem_append.mp path).elim (i.2.right_measured _) (i.2.left_measured _)
    · obtain ⟨ds,hds,m⟩ := List.mem_flatten.mp face
      exact (i.2.internal _ hds).1 _ m
  change i.2.shape.sector d = t
  apply sector_eq
  rw [← eq]
  symm
  rcases seen with hu | hv | ⟨k,hu|hv⟩
  · exact (Angles.trace ports.2.1 (.inl rfl) fu).read hu hm nr nl
  · exact (Angles.trace ports.2.2 (.inr rfl) fv).read hv hm nr nl
  · exact (records.frozen idx rows k).1.read hu hm nr nl
  · exact (records.frozen idx rows k).2.read hv hm nr nl

variable [DecidableEq J] [DecidableEq E] {pin : D → Option Int}

theorem Split.of_records (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (fu : Fresh i u) (fv : Fresh i v)
    (records : Records P i q) (small : Small i) (rows : A.Indexed q)
    (full : W.Complete q pin) {eligible : Finset J}
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    (prescribed : W.Prescribed P q) : A.CutOf i :=
  split.cutOf ports tags idx (records.marks ports fu fv) small rows full unfrozen
    (split.compatible ports idx rows fu fv records prescribed)

end Wiring
end ConvexOrthogonal.Oracle
