import ConvexOrthogonal.PlaneGraphs.ParallelOrder

/-!
# §3.4, co:14. Order at the other endpoint

Consecutive parallel ports delimit a digon. In fact a facial walk that
enters on one and leaves on the other has returned to the starting
vertex. Simplicity of that walk forces its next dart to be the initial
one. This argument also applies after a common reflection.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {V E : Type} {B : Incidence V E} {G : Plane E}
  [DecidableEq E] [Fintype V] {planar : (V → List V) → Prop}

namespace Rows
variable (R : B.Rows G) {v : V} {d e : Dart E}

theorem lower (tri : B.Triconnected) (v) : 3 ≤ (R.row v).length := by
  obtain ⟨k⟩ := B.exists_selector
  have h := k.lower tri R v
  rw [Selector.simple,List.length_map] at h
  exact h.trans (List.length_filter_le _ _)

omit [Fintype V] [DecidableEq E] in
theorem twin_row (hd : d ∈ R.row v) : d.twin ∈ R.row (B.tip d) :=
  (R.occ _ _).mpr ⟨((R.occ _ _).mp hd).1,rfl⟩

theorem consecutive (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (hd : d ∈ R.row v) (he : e ∈ R.row v)
    (eq : B.tip d = B.tip e) (ne : d ≠ e) :
    (CyclicNext (R.row v) d e ∨ CyclicNext (R.row v) e d) ∧
      ∀ f ∈ R.row v, B.tip f = B.tip d → f = d ∨ f = e := by
  obtain ⟨k⟩ := B.exists_selector
  obtain ⟨md,bd⟩ := (R.occ _ _).mp hd
  have be := ((R.occ _ _).mp he).2
  let j := k.replace d md
  have jd : j.keep d := by simp [j,Selector.keep,Selector.replace]
  have je : j.keep e = false := Bool.eq_false_iff.mpr fun h =>
    ne (j.unique md (bd.trans be.symm) eq jd h)
  obtain ⟨x,y,h,_⟩ := copies tri w del R j hd he jd je eq
  constructor
  · rcases h with h | h
    · exact .inl (next_change h.symm ⟨[],[e,x,y],rfl,rfl⟩)
    · exact .inr (next_change h.symm ⟨[],[d,x,y],rfl,rfl⟩)
  · intro f hf ft
    by_cases hfe : f = e
    · exact .inr hfe
    have lo := j.lower tri R v
    rw [Selector.simple,List.length_map] at lo
    have jf := (only_removed lo (R.upper _) he je).2 f hf hfe
    obtain ⟨mf,bf⟩ := (R.occ _ _).mp hf
    exact .inl (j.unique mf (bf.trans bd.symm) ft jf jd)

theorem opposite (tri : B.Triconnected) (faces : External.FaceBoundaries B)
    (hd : d ∈ R.row v) (he : e ∈ R.row v) (eq : B.tip d = B.tip e)
    (step : CyclicNext (R.row v) d e) :
    CyclicNext (R.row (B.tip d)) e.twin d.twin := by
  have mem : d.twin ∈ darts G.edges :=
    (mem_darts _ _).mpr (R.edges.mem_iff.mp ((R.occ _ _).mp hd).1)
  obtain ⟨l,hl,hd'⟩ := List.mem_flatten.mp (R.part.walks.mem_iff.mpr mem)
  have walk := face_cycle R.part R.rot hl
  obtain ⟨x,hx,hnext⟩ := Route.next_exists hd'
  have eqx : rotation G d = x := by simpa [Dart.twin] using walk.next hnext
  have hxe : x = e := eqx.symm.trans ((vertex_cycle R.part (R.listed v)).next step)
  clear eqx
  subst x
  have ve : e.twin ∈ R.row (B.tip d) := eq.symm ▸ R.twin_row he
  obtain ⟨a,ha,hs⟩ := Route.next_exists ve
  obtain ⟨b,hb,hb'⟩ := Route.next_exists hx
  have ea := (vertex_cycle R.part (R.listed _)).next hs
  have eb : rotation G e.twin = b := walk.next hb'
  obtain rfl := ea.symm.trans eb
  have close := faces tri R l hl _ (R.listed _) _ ha _ (R.twin_row hd) hb hd'
  exact close ▸ hs

theorem reflected_opposite (tri : B.Triconnected) (faces : External.FaceBoundaries B)
    (r : Bool) (hd : d ∈ R.row v) (he : e ∈ R.row v) (eq : B.tip d = B.tip e)
    (step : CyclicNext (order r (R.row v)) d e) :
    CyclicNext (order r (R.row (B.tip d))) e.twin d.twin := by
  cases r
  · exact R.opposite tri faces hd he eq step
  · have st : CyclicNext (R.row v) e d := by simpa [order] using step.reverse
    rw [eq]
    exact (R.opposite tri faces he hd eq.symm st).reverse

end Rows
end ConvexOrthogonal.Plane.Outer.Incidence
