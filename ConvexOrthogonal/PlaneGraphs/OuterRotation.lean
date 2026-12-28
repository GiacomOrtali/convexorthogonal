import ConvexOrthogonal.PlaneGraphs.OuterCycles
import ConvexOrthogonal.PlaneGraphs.SubIndex

/-!
# §3.4, co:14. Rotations determine face successors

A permutation of darts is obtained by multiplying the disjoint cyclic
permutations at the vertices. The face successor is the twin map followed
by this permutation, as specified by `Plane.FollowsRotation`.
-/
namespace ConvexOrthogonal.Plane.Outer
variable {A : Type} {σ : A → A} {l : List A}

theorem Cycle.next (h : Cycle σ l) {x y} (step : CyclicNext l x y) : σ x = y := by
  obtain ⟨a,b,rfl,hb⟩ := step
  have ht := h.rotated a.length
  rw [List.rotate_append_length_eq] at ht
  change Cycle σ (x :: (b ++ a)) at ht
  have e : (x :: (b ++ a)).map σ = b ++ a ++ [x] := by simpa [Cycle] using ht
  exact Option.some.inj ((congrArg List.head? e).trans hb)

private theorem follow_tail (a : List A) {x c : A} (lead : (a ++ [x]).head? = some c)
    (h : ∀ u v, CyclicNext (a ++ x :: l) u v → σ u = v) :
    (x :: l).map σ = l ++ [c] := by
  induction l generalizing a x with
  | nil =>
    have e := h x c ⟨a,[],rfl,lead⟩
    simp [e]
  | cons y ys ih =>
    have e := h x y ⟨a,y :: ys,rfl,rfl⟩
    rw [List.map_cons,e,List.cons_append]
    congr 1
    apply ih (a ++ [x])
    · cases a <;> simpa using lead
    · simpa [List.append_assoc] using h

theorem cycle_of_next (h : ∀ u v, CyclicNext l u v → σ u = v) : Cycle σ l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have eq := follow_tail (σ := σ) (x := x) (c := x) (l := xs) [] rfl h
    simpa [Cycle] using eq

section
variable [DecidableEq A]
private def cycles : List (List A) → Equiv.Perm A
  | [] => 1
  | u :: us => cycles us * u.formPerm

private theorem fixed {us : List (List A)} {x : A} (out : x ∉ us.flatten) :
    cycles us x = x := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatten_cons,List.mem_append,not_or] at out
    rw [cycles, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem out.1, ih out.2]

private theorem at_cycle (nd : l.Nodup) : Cycle l.formPerm l := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.formPerm_apply_getElem _ nd i, List.getElem_rotate]

private theorem at_row {us : List (List A)} (nd : us.flatten.Nodup) (hl : l ∈ us) :
    Cycle (cycles us) l := by
  induction us with
  | nil => contradiction
  | cons u us ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp hl with rfl | hv
    · refine Eq.trans ?_ (at_cycle nd.1)
      apply List.map_inj_left.mpr
      intro x hx
      rw [cycles, Equiv.Perm.mul_apply]
      apply fixed
      intro hm
      exact nd.2.2 _ (List.formPerm_apply_mem_of_mem hx) _ hm rfl
    · refine Eq.trans ?_ (ih nd.2.1 hv)
      apply List.map_inj_left.mpr
      intro x hx
      have out : x ∉ u := fun h => nd.2.2 x h x (List.mem_flatten.mpr ⟨l,hv,hx⟩) rfl
      rw [cycles, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem out]

end

variable {E : Type} [DecidableEq E] {G : Plane E}

def rotation (G : Plane E) := cycles G.vertices

theorem vertex_cycle (h : G.Partitions) {v} (hv : v ∈ G.vertices) : Cycle (rotation G) v :=
  at_row (h.vertices.nodup_iff.mpr h.darts_nodup) hv

theorem face_cycle (h : G.Partitions) (hf : G.FollowsRotation)
    {w} (hw : w ∈ G.outer :: G.inner) : Cycle (rotation G ∘ Dart.twin) w := by
  apply cycle_of_next
  intro x y he
  obtain ⟨v,hv,hn⟩ := hf _ hw _ _ he
  exact (vertex_cycle h hv).next hn

/-- The order on all darts follows from the local cyclic orders, without
a separate assumption on the matching of faces. -/
theorem Cycle.conjugate {B : Type} {τ : B → B} {u : List A} {v : List B}
    (hu : Cycle σ u) (hv : Cycle τ v) {p : A → B} (hr : (u.map p).IsRotated v)
    {x} (hx : x ∈ u) : τ (p x) = p (σ x) := by
  obtain ⟨n,eq⟩ := hr.symm
  have e := hv.rotated n
  rw [eq] at e
  have em : (u.map p).map τ = (u.map σ).map p := by rw [e,hu,List.map_rotate]
  rw [List.map_map,List.map_map] at em
  exact List.map_inj_left.mp em x hx

theorem Cycle.conjugate_reverse {B : Type} {τ : B → B} {u : List A} {v : List B}
    (hu : Cycle σ u) (hv : Cycle τ v) {p : A → B} (hr : (u.map p).reverse.IsRotated v)
    {x} (hx : x ∈ u) : τ (p (σ x)) = p x := by
  obtain ⟨n,eq⟩ := hr.symm
  have e := hv.rotated n
  rw [eq] at e
  have em : ((u.map σ).map p).map τ = u.map p := by
    have rev (w : List B) : (w.reverse.rotate 1).reverse.rotate 1 = w := by
      have hh (t : List B) : (t.rotate 1).reverse.rotate 1 = t.reverse := by
        cases t <;> simp
      simpa using hh w.reverse
    unfold Cycle at e
    rw [List.map_reverse] at e
    have hr := rev (u.map p)
    rw [← e,List.reverse_reverse] at hr
    rw [hu,List.map_rotate,List.map_rotate]
    exact hr
  rw [List.map_map,List.map_map] at em
  exact List.map_inj_left.mp em x hx

end ConvexOrthogonal.Plane.Outer
