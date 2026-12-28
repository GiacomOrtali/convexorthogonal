import ConvexOrthogonal.PlaneGraphs.Underlying

/-! §2 le:spqr. After removing any one edge of a triconnected
skeleton the graph is still biconnected. For a forbidden vertex
set of size at most one, connect each remaining vertex to a
common vertex different from both endpoints. On each such path
we can afford to avoid one more vertex, an endpoint of the
deleted edge. This argument also allows parallel copies. -/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {V E : Type} {B : Incidence V E} {e : E} {es : List E}

def without (B : Incidence V E) {e : E} {es : List E} (p : B.edges.Perm (e :: es)) :
    Incidence V E where
  edges := es
  base := B.base
  loopless d h := B.loopless d (p.mem_iff.mpr (List.mem_cons_of_mem _ h))

def avoiding (B : Incidence V E) (s : Finset V) (x y : V) :=
  B.Adj x y ∧ x ∉ s ∧ y ∉ s

structure Biconnected [Fintype V] (B : Incidence V E) : Prop where
  size : 3 ≤ Fintype.card V
  paths : ∀ s : Finset V, s.card ≤ 1 → ∀ v ∉ s, ∀ w ∉ s,
    Relation.ReflTransGen (B.avoiding s) v w

private theorem reverse {s : Finset V} {x y : V}
    (h : Relation.ReflTransGen (B.avoiding s) x y) :
    Relation.ReflTransGen (B.avoiding s) y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨⟨d,hd,a,b⟩,i,j⟩ := step
    exact .head ⟨⟨d.twin,hd,b,(B.tip_twin d).trans a⟩,j,i⟩ ih

variable [Fintype V]

theorem Triconnected.biconnected (tri : B.Triconnected) : B.Biconnected :=
  ⟨(by have := tri.size; omega),fun s h => tri.paths s (by omega)⟩

theorem Triconnected.without (tri : B.Triconnected) (p : B.edges.Perm (e :: es)) :
    (B.without p).Biconnected := by
  classical
  refine ⟨tri.biconnected.size,?_⟩
  intro s hs
  let a := B.base (e,false)
  let b := B.base (e,true)
  have diff : a ≠ b := B.loopless (e,false) (p.mem_iff.mpr List.mem_cons_self)
  obtain ⟨w,hw⟩ : ∃ w, w ∉ insert a (insert b s) := by
    by_contra! h
    have le := Finset.card_le_card (show Finset.univ ⊆ insert a (insert b s) from fun i _ => h i)
    rw [Finset.card_univ] at le
    have := tri.size
    have ca := Finset.card_insert_le a (insert b s)
    have cb := Finset.card_insert_le b s
    omega
  simp only [Finset.mem_insert,not_or] at hw
  have path (v : V) (hv : v ∉ s) : Relation.ReflTransGen ((B.without p).avoiding s) v w := by
    obtain ⟨z,hz,nv,nw⟩ : ∃ z, (z = a ∨ z = b) ∧ v ≠ z ∧ w ≠ z := by
      by_cases h : v = a
      · exact ⟨b,.inr rfl,fun eq => diff (h.symm.trans eq),hw.2.1⟩
      exact ⟨a,.inl rfl,h,hw.1⟩
    have map {u t} (step : B.avoiding (insert z s) u t) :
        (B.without p).avoiding s u t := by
      obtain ⟨⟨d,hd,i,j⟩,hu,ht⟩ := step
      simp only [Finset.mem_insert,not_or] at hu ht
      refine ⟨⟨d,?_,i,j⟩,hu.2,ht.2⟩
      apply (List.mem_cons.mp (p.mem_iff.mp hd)).resolve_left
      intro eq
      have nz : B.base d ≠ z := fun eq => hu.1 (i.symm.trans eq)
      have mz : B.tip d ≠ z := fun eq => ht.1 (j.symm.trans eq)
      obtain ⟨f,c⟩ := d
      change f = e at eq
      subst f
      cases c <;> rcases hz with rfl|rfl
      · exact nz rfl
      · exact mz rfl
      · exact mz rfl
      · exact nz rfl
    have lift {u t} (h : Relation.ReflTransGen (B.avoiding (insert z s)) u t) :
        Relation.ReflTransGen ((B.without p).avoiding s) u t := by
      induction h with
      | refl => exact .refl
      | tail _ step ih => exact .tail ih (map step)
    have count := Finset.card_insert_le z s
    exact lift (tri.paths (insert z s) (by omega) v (by simp [nv,hv]) w (by simp [nw,hw.2.2]))
  exact fun v hv u hu => (path v hv).trans (reverse (path u hu))

end ConvexOrthogonal.Plane.Outer.Incidence
