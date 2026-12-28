import ConvexOrthogonal.GeneralBiconnected.LensConnected
import ConvexOrthogonal.GeneralBiconnected.LensStart
import ConvexOrthogonal.GeneralBiconnected.LensForced
import ConvexOrthogonal.GeneralBiconnected.LensGadget

/-! §5.2, le:intrinsic-lens and le:lens-gadgets. Derive the possible
rows from an actual child in the plane incidence model. This proves
necessity, together with the equivalence of cap-free types on the same
assignment. The separate equal-cost moves on the local words still
require transport back to arbitrary embeddings. -/

namespace ConvexOrthogonal.Lens
open Letter
variable {E : Type} {G : Plane E} {p : PartialShape G} {u v : PoleSpec (Dart E)}
  {s : State u v}

/-- No restriction on the caps of the I paths. -/
def CapFree (p : PartialShape G) : Prop :=
  (p.kind.left = .O → caps p.L = 0) ∧ (p.kind.right = .O → caps p.R = 0)

def ListedShape (p : PartialShape G) (s : State u v) : Prop :=
  p.L ≠ [] ∧ p.R ≠ [] ∧ NoPair T p.L ∧ NoPair T p.R ∧
  NoPair F p.L ∧ NoPair F p.R ∧
  s.portU.alpha + u.inside.length = 5 ∧ s.portV.alpha + v.inside.length = 5 ∧
  (s.L,s.R) ∈ listed u.inside.length v.inside.length

theorem stems (hs : p.HasState s) (hf : G.FollowsRotation) (conn : G.DartConnected)
    (reg : Parallel.RegularSides p s.portU s.portV) (nc : NonChain G) :
    (u.inside.length = 1 → HasStem p.L p.R) ∧
    (v.inside.length = 1 → HasStem p.R p.L) := by
  have bad := Boundary.bad_exists p conn nc
  constructor
  · intro hu
    exact (Boundary.begin_walk p hf (.inl p.cut) p.right_measured p.left_measured
      hs.2.2.2.1 hs.2.2.2.2 hu reg.left reg.right_end bad).stem
  · intro hv
    exact (Boundary.begin_walk p hf (.inr p.cut) p.left_measured p.right_measured
      hs.2.2.2.2 hs.2.2.2.1 hv reg.right reg.left_end bad).stem

private theorem inner_free {k : PathType} {w : Word} (h : Admissible k w)
    (cap : k = .O → caps w = 0) : NoPair F w := by
  cases k with
  | I => exact h.1
  | O => exact cap rfl

theorem classify_plane (hs : p.HasState s) (hf : G.FollowsRotation) (conn : G.DartConnected)
    (reg : Parallel.RegularSides p s.portU s.portV) (nc : NonChain G)
    (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length) (caps : CapFree p) :
    ListedShape p s := by
  obtain ⟨stemU,stemV⟩ := stems hs hf conn reg nc
  have hl := inner_free p.left_ok caps.1
  have hr := inner_free p.right_ok caps.2
  obtain ⟨l,r,lt,rt,more⟩ := necessary s p.L p.R hu hv stemU stemV hl hr hs.2.1 hs.2.2.1
  exact ⟨l,r,lt,rt,hl,hr,more⟩

/-- A witness on a given embedding can be relabelled with any of the three
types. In particular its bend assignment and cost remain unchanged. -/
theorem ListedShape.retype (h : ListedShape p s) (hs : p.HasState s) (k : PairType) :
    ∃ (q : PartialShape G) (t : State u v),
      q.HasState t ∧ q.kind = k ∧ CapFree q ∧ t.portU = s.portU ∧ t.portV = s.portV ∧
      q.L = p.L ∧ q.R = p.R ∧ q.shape = p.shape ∧ q.angle = p.angle ∧
      q.left = p.left ∧ q.right = p.right ∧ G.cost q.shape = G.cost p.shape := by
  obtain ⟨_,_,lt,rt,lf,rf,_⟩ := h
  have ok (t : PathType) (w : Word) (ht : NoPair T w) (hf : NoPair F w) :
      Admissible t w := by
    cases t with
    | I => exact ⟨hf,by intro h; contradiction⟩
    | O => exact ⟨ht,fun _ => by change caps w = 0 at hf; omega⟩
  let q : PartialShape G := { p with
    kind := k
    left_ok := ok _ p.L lt lf
    right_ok := ok _ p.R rt rf }
  let t : State u v := { s with
    kind := k
    realL := ⟨p.L,q.left_ok,hs.2.1⟩, realR := ⟨p.R,q.right_ok,hs.2.2.1⟩ }
  exact ⟨q,t,⟨rfl,hs.2.1,hs.2.2.1,hs.2.2.2⟩,rfl,⟨fun _ => lf,fun _ => rf⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ListedShape.produces (h : ListedShape p s) :
    Produces u.inside.length v.inside.length (s.L,s.R) := by
  obtain ⟨_,_,_,_,_,_,_,_,mem⟩ := h
  exact (produces_iff _ _ _).mpr mem

open SPQR
variable {N V : Type} {D : Data N E V} {c r : N}

/-- The skeleton incidences at the two endpoints of the virtual edge.
The two stars use the neighbor-side convention for naming the poles. -/
structure RChild (D : Data N E V) (c r : N) (u v : PoleSpec (Dart E)) where
  edge : D.tree.adj c r
  starU : RStar D r (D.poles c r).1
  starV : RStar D r (D.poles c r).2
  atU : AtPort D c r (D.poles c r).1 u
  atV : AtPort D c r (D.poles c r).2 v
  sep : ∀ b, D.tree.adj b r →
    ConvexOrthogonal.Boundary.Separation D.endpoints (D.expansion b r) (D.poles b r)

theorem RChild.exterior (e : RChild D c r u v) :
    2 ≤ u.outside.length ∧ 2 ≤ v.outside.length :=
  ⟨e.starU.outside_of_separations e.atU (fun b hb => e.sep b ((e.starU.incident b).mp hb).1),
   e.starV.outside_of_separations e.atV (fun b hb => e.sep b ((e.starV.incident b).mp hb).1)⟩

/-- le:intrinsic-lens, the non-emptiness, alternation and classification
part, including the two exposed angles in the proof. -/
theorem intrinsic_lens (e : RChild D c r u v) (hs : p.HasState s)
    (hf : G.FollowsRotation) (conn : G.DartConnected)
    (reg : Parallel.RegularSides p s.portU s.portV) (nc : NonChain G) (ht : p.kind = .II) :
    ListedShape p s := by
  apply classify_plane hs hf conn reg nc e.exterior.1 e.exterior.2
  simp [CapFree,ht,PairType.left,PairType.right]

/-- Every representation of a permitted type with no O caps supplies
a lens output. No lower bound on the outside degree or stem is an input. -/
theorem lens_output (e : RChild D c r u v) (hs : p.HasState s)
    (hf : G.FollowsRotation) (conn : G.DartConnected)
    (reg : Parallel.RegularSides p s.portU s.portV) (nc : NonChain G) (hc : CapFree p) :
    Produces u.inside.length v.inside.length (s.L,s.R) :=
  (classify_plane hs hf conn reg nc e.exterior.1 e.exterior.2 hc).produces

end ConvexOrthogonal.Lens

