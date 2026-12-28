import ConvexOrthogonal.GeneralBiconnected.LensShift
import ConvexOrthogonal.GeneralBiconnected.LensStart
import ConvexOrthogonal.GeneralBiconnected.LensConnected

/-! §5.2, le:intrinsic-lens. Complete the local move as a new partial
representation on the very same rotation system, with the same full
records at the two degree-one poles. No internal face changes. -/
namespace ConvexOrthogonal.Lens
open Letter PartialShape
variable {E : Type} {G : Plane E} {p q : PartialShape G} {u v : PoleSpec (Dart E)}
  {s : State u v} {z : Shape E} {f : Dart E → Int}

namespace Boundary.Patch

variable (h : Patch p p.left p.right z f)
include h

theorem internal {l : List (Dart E)} (hl : l ∈ G.inner) :
    (∀ d ∈ l, f d = sectorSize (z.sector d)) ∧
    rot (z.boundary l) = 4 ∧ CyclicNoPair .F (z.boundary l) := by
  obtain ⟨hm,ht⟩ := p.internal _ hl
  have nd := p.partition.walks.symm.nodup (Plane.darts_nodup _ p.partition.unique)
  rw [List.flatten_cons,p.cut,List.nodup_append] at nd
  have hb : z.boundary l = p.shape.boundary l := by
    unfold Shape.boundary
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    have away := h.away x (fun he => nd.2.2 _ he x (List.mem_flatten.mpr ⟨l,hl,hx⟩) rfl)
    rw [Shape.chunk,Shape.chunk,away.2.1,away.2.2]
  rw [hb]
  exact ⟨fun d hd => h.valid.measure d (hm d hd),ht⟩

def shifted (k : p.kind = .II) : PartialShape G where
  shape := z
  angle := f
  left := p.left
  right := p.right
  kind := .II
  partition := p.partition
  euler := p.euler
  sectors := h.valid.sum
  sizes := h.valid.sizes
  internal := fun _ h' => h.internal h'
  cut := p.cut
  left_measured := fun d hd => h.valid.measure d (p.left_measured d hd)
  right_measured := fun d hd => h.valid.measure d (p.right_measured d hd)
  left_ok := by
    have hl := p.left_ok
    have hr := p.right_ok
    rw [k] at hl hr
    exact ⟨(h.change.spec hl.1 hr.1).1,by intro h; contradiction⟩
  right_ok := by
    have hl := p.left_ok
    have hr := p.right_ok
    rw [k] at hl hr
    exact ⟨(h.change.spec hl.1 hr.1).2.1,by intro h; contradiction⟩

omit h in
private theorem preserve_single {d : Dart E} {a : PortRecord u}
    (h : p.MatchesAt d a) (one : u.inside.length = 1) (eq : q.angle d = p.angle d) :
    q.MatchesAt d a := by
  obtain ⟨b,hb,he,hi,ho⟩ := h
  have len : b.length = 1 := by rw [← he,a.block_perm.length_eq,one]
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨[e],hb,he,?_,by rw [eq,ho]⟩
  simpa [angles] using hi

theorem shifted_state (k : p.kind = .II) (hs : p.HasState s)
    (du : u.inside.length = 1) (dv : v.inside.length = 1) :
    ∃ t : State u v, (h.shifted k).HasState t ∧
      t.portU = s.portU ∧ t.portV = s.portV := by
  let q := h.shifted k
  have hu : q.MatchesAt q.right.start s.portU := preserve_single hs.2.2.2.1 du h.startO.1
  have hv : q.MatchesAt q.left.start s.portV := preserve_single hs.2.2.2.2 dv h.startI.1
  let t : State u v := {
    portU := s.portU, portV := s.portV, kind := q.kind, L := summary q.L, R := summary q.R
    realL := ⟨q.L,q.left_ok,rfl⟩, realR := ⟨q.R,q.right_ok,rfl⟩
    balance := by rw [hu.spec.2.2,hv.spec.2.2]; exact q.balance }
  exact ⟨t,⟨rfl,rfl,rfl,hu,hv⟩,rfl,rfl⟩

end Boundary.Patch

/-- Move from the (T,F) or (FT,FT) case towards the other reflection
class, retaining all original incidences and not increasing bend cost. -/
theorem move_plane (hs : p.HasState s) (hf : G.FollowsRotation) (conn : G.DartConnected)
    (reg : Parallel.RegularSides p s.portU s.portV) (nc : NonChain G) (ht : p.kind = .II)
    (du : u.inside.length = 1) (dv : v.inside.length = 1)
    (hl : p.L.getLast? = some T) (hr : p.R.head? = some F) :
    ∃ (q : PartialShape G) (t : State u v), q.HasState t ∧ q.kind = .II ∧
      Parallel.RegularSides q t.portU t.portV ∧ q.left = p.left ∧ q.right = p.right ∧
      t.portU = s.portU ∧ t.portV = s.portV ∧ Branch.Change p.L p.R q.L q.R ∧
      G.cost q.shape ≤ G.cost p.shape := by
  have walk := Boundary.begin_walk p hf (.inl p.cut) p.right_measured p.left_measured
    hs.2.2.2.1 hs.2.2.2.2 du reg.left reg.right_end (Boundary.bad_exists p conn nc)
  obtain ⟨z,f,h⟩ := Boundary.move walk hl hr
  change Boundary.Patch p p.left p.right z f at h
  obtain ⟨t,hq,hu,hv⟩ := h.shifted_state ht hs du dv
  refine ⟨h.shifted ht,t,hq,rfl,?_,rfl,rfl,hu,hv,h.change,h.valid.cost⟩
  rw [hu,hv]
  exact ⟨reg.inner,reg.left,reg.right,reg.left_end,reg.right_end⟩

end ConvexOrthogonal.Lens

