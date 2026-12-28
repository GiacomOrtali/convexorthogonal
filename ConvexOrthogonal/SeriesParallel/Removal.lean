import ConvexOrthogonal.SeriesParallel.BoundaryFaces

/-!
§4.1 `le:22`, root case. Cut the two faces and the two vertex rotations
at the designated pair of opposite darts. The four lists are derived from
a loopless plane rotation system. In particular it is not assumed that
the two remaining boundary paths are nonempty.
-/

namespace ConvexOrthogonal
namespace Plane
variable {E : Type} {G : Plane E} {d : Dart E}

def Loopless (G : Plane E) := ∀ v ∈ G.vertices, ∀ x ∈ v, x.twin ∉ v

/-- The order left by deleting x and reading immediately after its position. -/
def After (l : List (Dart E)) (x : Dart E) (xs : List (Dart E)) :=
  ∃ a b, l = a ++ x :: b ∧ xs = b ++ a

/-- Incidence data at a designated dart. The endpoint of d is u. The
outside path R goes from u to v and the inside path L returns to u. -/
structure Removal (G : Plane E) (d : Dart E) where
  R : Side E
  L : Side E
  edges : List E
  inner : List (List (Dart E))
  vertices : List (List (Dart E))
  face : List (Dart E)
  u : List (Dart E)
  v : List (Dart E)
  ur : List (Dart E)
  vr : List (Dart E)
  es : G.edges.Perm (d.1 :: edges)
  fs : G.inner.Perm (face :: inner)
  vs : G.vertices.Perm (u :: v :: vertices)
  outerCut : After G.outer d R.darts
  innerCut : After face d.twin L.darts
  atU : After u d.twin (R.start :: ur)
  atV : After v d (L.start :: vr)

namespace After
variable {l xs : List (Dart E)} {x : Dart E}

theorem perm (h : After l d xs) : l.Perm (d :: xs) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)

theorem mem (h : After l d xs) : d ∈ l := h.perm.mem_iff.mpr (by simp)

theorem next (h : After l d (x :: xs)) : CyclicNext l d x := by
  obtain ⟨a,b,rfl,he⟩ := h
  exact ⟨a,b,rfl,by rw [← he]; rfl⟩

theorem of_next (h : CyclicNext l d x) (hd : d ≠ x) :
    ∃ ys, After l d (x :: ys) := by
  obtain ⟨a,b,rfl,he⟩ := h
  cases hba : b ++ a with
  | nil =>
    rw [hba] at he
    exact (hd (Option.some.inj he)).elim
  | cons y ys =>
    rw [hba] at he
    have hy : y = x := Option.some.inj he
    subst y
    exact ⟨ys,a,b,rfl,hba.symm⟩

theorem nonempty_face (hf : G.FollowsRotation) (hn : G.Loopless)
    (hl : l ∈ G.outer :: G.inner) (h : After l d xs) : xs ≠ [] := by
  intro he
  obtain ⟨a,b,rfl,hr⟩ := h
  have ha : b ++ a = [] := hr.symm.trans he
  have hcy : CyclicNext (a ++ d :: b) d d := ⟨a,b,rfl,by rw [ha]; rfl⟩
  obtain ⟨u,hu,hv⟩ := hf _ hl _ _ hcy
  have hd : d ∈ u := by
    obtain ⟨s,t,eq,_⟩ := hv.reverse
    rw [← List.mem_reverse,eq]; simp
  exact hn _ hu d hd (by obtain ⟨i,j,rfl,_⟩ := hv; simp)

end After

private theorem two_members {α : Type} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : x ≠ y) : ∃ rest, l.Perm (x :: y :: rest) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have he : y ∈ x :: (a ++ b) := List.perm_middle.mem_iff.mp hy
  obtain ⟨c,e,hce⟩ := List.mem_iff_append.mp ((List.mem_cons.mp he).resolve_left (Ne.symm h))
  refine ⟨c ++ e,List.perm_middle.trans (List.Perm.cons x ?_)⟩
  rw [hce]
  exact List.perm_middle

private theorem next_at {x y : Dart E} {v : List (Dart E)} (h : CyclicNext v x y) :
    x ∈ v ∧ y ∈ v := by
  constructor
  · obtain ⟨i,j,rfl,_⟩ := h; simp
  · obtain ⟨i,j,he,_⟩ := h.reverse
    rw [← List.mem_reverse, he]; simp

/-- Arbitrary fixed dart directions. Only the twin of the selected dart
has to lie on a different face. -/
theorem removal_twin (hp : G.Partitions) (hf : G.FollowsRotation) (hn : G.Loopless)
    (ho : d.twin ∉ G.outer)
    (a b : List (Dart E)) (cut : G.outer = a ++ d :: b) :
    ∃ r : Removal G d, r.R.darts = b ++ a := by
  have he : d.1 ∈ G.edges := by
    apply (mem_darts d _).mp
    exact hp.walks.mem_iff.mp (List.mem_flatten.mpr
      ⟨G.outer,by simp,by rw [cut]; simp⟩)
  have hi : d.twin ∈ G.inner.flatten := by
    have := hp.walks.mem_iff.mpr ((mem_darts d.twin _).mpr he)
    rw [List.flatten_cons] at this
    exact (List.mem_append.mp this).resolve_left ho
  obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hi
  obtain ⟨i,j,hij⟩ := List.mem_iff_append.mp hx
  have hor : After G.outer d (b ++ a) := ⟨a,b,cut,rfl⟩
  have hin : After l d.twin (j ++ i) := ⟨i,j,hij,rfl⟩
  have hl' : l ∈ G.outer :: G.inner := List.mem_cons_of_mem _ hl
  obtain ⟨R,hr⟩ : ∃ p : Side E, p.darts = b ++ a := by
    have h := hor.nonempty_face hf hn (by simp)
    cases e : b ++ a with
    | nil => contradiction
    | cons x xs => exact ⟨⟨x,xs⟩,rfl⟩
  obtain ⟨L,hlp⟩ : ∃ p : Side E, p.darts = j ++ i := by
    have h := hin.nonempty_face hf hn hl'
    cases e : j ++ i with
    | nil => contradiction
    | cons x xs => exact ⟨⟨x,xs⟩,rfl⟩
  rw [← hr] at hor
  rw [← hlp] at hin
  obtain ⟨u,hu,hnu⟩ := hf G.outer (by simp) _ _ hor.next
  obtain ⟨v,hv,hnv⟩ := hf l hl' _ _ hin.next
  have twin : d.twin.twin = d := by simp [Dart.twin]
  rw [twin] at hnv
  have huv : u ≠ v := by
    intro heq
    subst v
    exact hn u hu d (next_at hnv).1 (next_at hnu).1
  obtain ⟨ur,har⟩ := After.of_next hnu (by
    intro heq
    have eq : d.twin = R.start := heq
    have he := hor.perm.mem_iff.mpr (show d.twin ∈ d :: R.darts by simp [Side.darts, eq])
    exact ho he)
  obtain ⟨vr,hbr⟩ := After.of_next hnv (by
    intro heq
    have hd := hp.walks.symm.nodup (darts_nodup _ hp.unique)
    rw [List.flatten_cons] at hd
    have hm : d ∈ l := hin.perm.mem_iff.mpr (by simp [Side.darts,heq])
    exact (List.nodup_append.mp hd).2.2 d hor.mem d
      (List.mem_flatten.mpr ⟨_,hl,hm⟩) rfl)
  obtain ⟨vs,hvs⟩ := two_members hu hv huv
  obtain ⟨f,g,hfg⟩ := List.mem_iff_append.mp hl
  obtain ⟨s,t,hst⟩ := List.mem_iff_append.mp he
  exact ⟨⟨R,L,s ++ t,f ++ g,vs,l,u,v,ur,vr,
    by rw [hst]; exact List.perm_middle,
    by rw [hfg]; exact List.perm_middle, hvs, hor, hin, har, hbr⟩, hr⟩

/-- Specialization to the orientation used in the fixed-embedding flow. -/
theorem removal_at (hp : G.Partitions) (hf : G.FollowsRotation) (hn : G.Loopless)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (a b : List (Dart E)) (cut : G.outer = a ++ d :: b) :
    ∃ r : Removal G d, r.R.darts = b ++ a := by
  apply removal_twin hp hf hn _ a b cut
  have he : d.1 ∈ G.edges := by
    apply (mem_darts d _).mp
    exact hp.walks.mem_iff.mp (List.mem_flatten.mpr
      ⟨G.outer,by simp,by rw [cut]; simp⟩)
  obtain ⟨e,z⟩ := d
  cases z with
  | true => exact orient e he
  | false => exact (orient e he (by rw [cut]; simp)).elim

end Plane
end ConvexOrthogonal

