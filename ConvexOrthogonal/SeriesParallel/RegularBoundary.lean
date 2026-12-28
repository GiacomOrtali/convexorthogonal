import ConvexOrthogonal.SeriesParallel.QShape
import ConvexOrthogonal.SeriesParallel.JoinConnectivity

/-! §§4.1–4.3. Simplicity before choosing an angle or a state.
The last vertex of each side is represented by the first dart of the
other side. It must not occur in the interior of the path. The full
outer walk of a series composition need not itself be simple. -/
namespace ConvexOrthogonal
variable {E : Type} {G H K : Plane E} {l r : Side E} {u v : PoleSpec (Dart E)}
  {a : PortRecord u} {b : PortRecord v} {p : PartialShape G}

structure Plane.RegularBoundary (G : Plane E) (l r : Side E) : Prop where
  inner : ∀ w ∈ G.inner, G.SimpleFace w
  left : G.SimpleFace (r.start :: l.darts)
  right : G.SimpleFace (l.start :: r.darts)

theorem Plane.SimpleFace.subset {w z : List (Dart E)} (h : G.SimpleFace w) (sub : z ⊆ w) :
    G.SimpleFace z := fun _ hv _ hi _ hj hx hy => h _ hv _ hi _ hj (sub hx) (sub hy)

private theorem side_end {block : List (Dart E)}
    (hl : G.SimpleFace (r.start :: l.darts)) (nd : (r.darts ++ l.darts).Nodup)
    (ord : PartialShape.PoleOrder G r.start block) :
    ∀ i ∈ l.darts, i ∉ block := by
  obtain ⟨hd,x,y,hv,e⟩ := ord
  have hr : r.start ∈ x ++ y :=
    List.perm_append_comm.mem_iff.mp (by rw [e]; exact List.mem_of_mem_head? hd)
  intro i hi hm
  have hi' : i ∈ x ++ y := List.perm_append_comm.mem_iff.mp (by rwa [e])
  exact (List.nodup_append.mp nd).2.2 r.start List.mem_cons_self i hi
    (hl _ hv _ hr _ hi' List.mem_cons_self (List.mem_cons_of_mem _ hi))

theorem Plane.RegularBoundary.sides (h : G.RegularBoundary p.left p.right)
    (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b) :
    Parallel.RegularSides p a b := by
  have nd := p.partition.outer_nodup
  rw [p.cut] at nd
  exact ⟨h.inner,h.left.subset (List.subset_cons_of_subset _ (fun _ hx => hx)),
    h.right.subset (List.subset_cons_of_subset _ (fun _ hx => hx)),
    side_end h.left nd hu.spec.1,
    side_end h.right (List.perm_append_comm.nodup nd) hv.spec.1⟩

private theorem close_side {block : List (Dart E)}
    (hp : G.Partitions) (h : G.SimpleFace l.darts)
    (avoid : ∀ i ∈ l.darts, i ∉ block) (order : PartialShape.PoleOrder G r.start block) :
    G.SimpleFace (r.start :: l.darts) := by
  obtain ⟨hd,x,y,hv,e⟩ := order
  have hr : r.start ∈ x ++ y :=
    List.perm_append_comm.mem_iff.mp (by rw [e]; exact List.mem_of_mem_head? hd)
  have no (w) (hw : w ∈ G.vertices) (hstart : r.start ∈ w) (i) (hi : i ∈ w) (hm : i ∈ l.darts) :
      False := by
    obtain ⟨q,z,hz⟩ := List.mem_iff_append.mp hv
    have nd := hp.vertices.symm.nodup (Plane.darts_nodup _ hp.unique)
    rw [hz,List.flatten_append,List.flatten_cons,List.nodup_append] at nd
    rw [hz] at hw
    rcases List.mem_append.mp hw with hh | hh
    · exact nd.2.2 _ (List.mem_flatten.mpr ⟨_,hh,hstart⟩) _ (List.mem_append_left _ hr) rfl
    rcases List.mem_cons.mp hh with rfl | hh
    · exact avoid i hm (by rw [← e]; exact List.perm_append_comm.mem_iff.mp hi)
    exact (List.nodup_append.mp nd.2.1).2.2 _ hr _ (List.mem_flatten.mpr ⟨_,hh,hstart⟩) rfl
  intro w hw i hi j hj hi' hj'
  rcases List.mem_cons.mp hi' with rfl | h₁ <;> rcases List.mem_cons.mp hj' with rfl | h₂
  · rfl
  · exact (no w hw hi _ hj h₂).elim
  · exact (no w hw hj _ hi h₁).elim
  · exact h w hw i hi j hj h₁ h₂

theorem Parallel.RegularSides.boundary (h : Parallel.RegularSides p a b)
    (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b) :
    G.RegularBoundary p.left p.right :=
  ⟨h.inner,close_side p.partition h.left h.left_end hu.spec.1,
    close_side p.partition h.right h.right_end hv.spec.1⟩

namespace Boundary
variable {w z x y : List (Dart E)}

/-- A segment drawn from a single child, possibly empty. -/
structure Segment (G : Plane E) (w : List (Dart E)) : Prop where
  simple : G.SimpleFace w
  belongs : ∀ d ∈ w, d.1 ∈ G.edges

theorem Segment.empty (G : Plane E) : Segment G [] :=
  ⟨by simp [Plane.SimpleFace],by simp⟩

theorem Segment.subset (h : Segment G w) (sub : z ⊆ w) : Segment G z :=
  ⟨h.simple.subset sub,fun _ hi => h.belongs _ (sub hi)⟩

theorem segments (h : G.RegularBoundary l r) (hp : G.Partitions)
    (cut : G.outer = r.darts ++ l.darts) :
    Segment G (r.start :: l.darts) ∧ Segment G (l.start :: r.darts) ∧
    ∀ w ∈ G.inner, Segment G w := by
  have mem {d} (hd : d ∈ r.darts ++ l.darts) : d.1 ∈ G.edges :=
    (Plane.mem_darts _ _).mp (hp.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,by rwa [cut]⟩))
  refine ⟨⟨h.left,?_⟩,⟨h.right,?_⟩,fun w hw => ⟨h.inner w hw,?_⟩⟩
  · intro d hd
    exact mem ((List.mem_cons.mp hd).elim (fun eq => eq ▸ List.mem_append_left _ List.mem_cons_self)
      (List.mem_append_right _))
  · intro d hd
    exact mem ((List.mem_cons.mp hd).elim (fun eq => eq ▸ List.mem_append_right _ List.mem_cons_self)
      (List.mem_append_left _))
  · exact fun _ hi => (Plane.mem_darts _ _).mp (hp.walks.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_of_mem _ hw,hi⟩))

def Once (v w : List (Dart E)) :=
  ∀ i ∈ v, ∀ k ∈ v, i ∈ w → k ∈ w → i = k

structure Split (G H : Plane E) (w z : List (Dart E)) : Prop where
  disjoint : (G.edges ++ H.edges).Nodup
  first : Segment G w
  second : Segment H z

namespace Split
variable (h : Split G H w z)
include h

private theorem fromA (pg : G.Partitions) (hx : x ∈ G.vertices)
    {i} (hi : i ∈ x) (hm : i ∈ w ++ z) : i ∈ w := by
  have he := (Plane.mem_darts _ _).mp (pg.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hx,hi⟩))
  exact (List.mem_append.mp hm).resolve_right (fun hs =>
    (List.nodup_append.mp h.disjoint).2.2 _ he _ (h.second.belongs i hs) rfl)

private theorem fromB (ph : H.Partitions) (hy : y ∈ H.vertices)
    {i} (hi : i ∈ y) (hm : i ∈ w ++ z) : i ∈ z := by
  have he := (Plane.mem_darts _ _).mp (ph.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hy,hi⟩))
  exact (List.mem_append.mp hm).resolve_left (fun hs =>
    (List.nodup_append.mp h.disjoint).2.2 _ (h.first.belongs i hs) _ he rfl)

theorem first_only (hp : G.Partitions) (hx : x ∈ G.vertices) : Once x (w ++ z) :=
  fun _ hi _ hj a b => h.first.simple _ hx _ hi _ hj (h.fromA hp hx hi a) (h.fromA hp hx hj b)

theorem second_only (hp : H.Partitions) (hy : y ∈ H.vertices) : Once y (w ++ z) :=
  fun _ hi _ hj a b => h.second.simple _ hy _ hi _ hj (h.fromB hp hy hi a) (h.fromB hp hy hj b)

theorem merge (pg : G.Partitions) (ph : H.Partitions)
    (hx : x ∈ G.vertices) (hy : y ∈ H.vertices)
    (single : (∀ i ∈ w, i ∉ x) ∨ (∀ i ∈ z, i ∉ y)) : Once (x ++ y) (w ++ z) := by
  intro i hi k hk hi' hk'
  rcases List.mem_append.mp hi with a | b <;> rcases List.mem_append.mp hk with c | d
  · exact h.first_only pg hx _ a _ c hi' hk'
  · exact (single.elim (fun t => t i (h.fromA pg hx a hi') a) (fun t => t k (h.fromB ph hy d hk') d)).elim
  · exact (single.elim (fun t => t k (h.fromA pg hx c hk') c) (fun t => t i (h.fromB ph hy b hi') b)).elim
  · exact h.second_only ph hy _ b _ d hi' hk'

end Split

theorem merge (A : Series.Branch G) (B : Series.Branch H) (h : Split G H w z)
    (single : (∀ i ∈ w, i ∉ A.darts) ∨ (∀ i ∈ z, i ∉ B.darts)) :
    Once (A.darts ++ B.darts) (w ++ z) := by
  have ha := A.split.mem_iff.mpr List.mem_cons_self
  have hb := B.split.mem_iff.mpr List.mem_cons_self
  rw [Series.Branch.darts,Series.Branch.darts,← A.block,← B.block] at single ⊢
  have ok := h.merge A.partition B.partition ha hb
    (single.imp (fun no i hi p => no i hi (List.perm_append_comm.mem_iff.mp p))
      (fun no i hi p => no i hi (List.perm_append_comm.mem_iff.mp p)))
  have perm := (List.perm_append_comm (l₁:=A.after) (l₂:=A.before)).append
    (List.perm_append_comm (l₁:=B.after) (l₂:=B.before))
  exact fun _ hi _ hj => ok _ (perm.mem_iff.mp hi) _ (perm.mem_iff.mp hj)

theorem no_left (A : Series.Branch G) (h : G.RegularBoundary l r)
    (cut : G.outer = r.darts ++ l.darts) (head : A.d = r.start) :
    ∀ i ∈ l.darts, i ∉ A.darts := by
  have nd := A.partition.outer_nodup
  rw [cut] at nd
  exact side_end h.left nd ⟨congrArg some head,A.before,A.after,
    A.split.mem_iff.mpr List.mem_cons_self,A.block⟩

theorem no_right (A : Series.Branch G) (h : G.RegularBoundary l r)
    (cut : G.outer = r.darts ++ l.darts) (head : A.d = l.start) :
    ∀ i ∈ r.darts, i ∉ A.darts := by
  have nd := A.partition.outer_nodup
  rw [cut] at nd
  exact side_end h.right (List.perm_append_comm.nodup nd) ⟨congrArg some head,A.before,A.after,
    A.split.mem_iff.mpr List.mem_cons_self,A.block⟩

end Boundary
end ConvexOrthogonal
