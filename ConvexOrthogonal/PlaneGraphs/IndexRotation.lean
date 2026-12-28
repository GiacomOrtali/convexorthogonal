import ConvexOrthogonal.PlaneGraphs.Ribbon
import ConvexOrthogonal.PlaneGraphs.OuterRotation

/-!
# Transporting cyclic orders between indices and dart names (§3.4)
-/

namespace ConvexOrthogonal
open Plane.Outer

namespace Plane.Outer.Cycle
variable {C : Type} {σ : C → C} {l : List C}

theorem of_order (h : ∀ i (hi : i < l.length), σ l[i] =
    if h : i+1 < l.length then l[i+1] else l[0]'(by omega)) : Cycle σ l := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_rotate, h]
  split
  next h => simp [Nat.mod_eq_of_lt h]
  next h =>
    have he : i+1 = l.length := by simp at hi; omega
    simp [he]

private theorem from_head (h : Cycle σ l) {x : C} (hx : l.head? = some x)
    {y} (hy : y ∈ l) : Orbit σ x y := by
  have walk (i : ℕ) {z} (hz : (l.rotate i).head? = some z) : Orbit σ x z := by
    induction i generalizing z with
    | zero =>
      simp [hx] at hz
      subst z
      exact .refl _
    | succ i ih =>
      rw [← List.rotate_rotate, ← h.rotated i, List.head?_map] at hz
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hz
      exact (ih hu).trans (.step u)
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
  apply walk i
  rw [List.head?_rotate hi,List.getElem?_eq_getElem hi,he]

theorem orbit (h : Cycle σ l) {x y} (hx : x ∈ l) (hy : y ∈ l) : Orbit σ x y := by
  cases l with
  | nil => contradiction
  | cons z zs =>
    exact (h.from_head (x := z) rfl hx).symm.trans (h.from_head rfl hy)

end Plane.Outer.Cycle

namespace Layout.Index
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

noncomputable def move (σ : Equiv.Perm C) : D → D :=
  Function.extend I.name (I.name ∘ σ) id

@[simp] theorem move_name (σ : Equiv.Perm C) (c : C) :
    I.move σ (I.name c) = I.name (σ c) := by
  rw [move, I.unique.extend_apply]
  rfl

theorem move_undo (σ : Equiv.Perm C) (d : D) : I.move σ.symm (I.move σ d) = d := by
  by_cases h : ∃ c, I.name c = d
  · obtain ⟨c,rfl⟩ := h
    simp
  · simp [move, Function.extend, h]

theorem boundary_cycle (q : F) : Cycle I.next (I.boundary q) :=
  Cycle.of_order (I.order q)

theorem face_orbit (i j : C) : I.face i = I.face j ↔ Orbit I.next i j := by
  constructor
  · intro h
    exact (I.boundary_cycle (I.face j)).orbit ((I.on_face _ _).mpr h) ((I.on_face _ _).mpr rfl)
  · exact fun h => h.invariant _ I.same_face

theorem named_face {q} (hq : q ∈ G.faces) : Cycle (I.move I.next) q.2 := by
  obtain ⟨k,rfl⟩ := (I.face_lists _).mp hq
  exact (I.boundary_cycle k).transport I.name (fun c _ => I.move_name _ c)

theorem at_vertices [Finite C] :
    ∃ σ : Equiv.Perm C, (∀ i j, I.owner i = I.owner j ↔ Orbit σ i j) ∧
      ∀ l ∈ G.vertices, Cycle (I.move σ) l := by
  obtain ⟨σ,same,order⟩ := Indexing.cycle I.corners I.owner I.v_unique I.at_vertex
  have cyc (v) : Cycle σ (I.corners v) := Cycle.of_order (order v)
  refine ⟨σ,fun i j => ⟨fun h => ?_,fun h => h.invariant _ same⟩,?_⟩
  · exact (cyc (I.owner j)).orbit ((I.at_vertex _ _).mpr h) ((I.at_vertex _ _).mpr rfl)
  · intro l hl
    obtain ⟨v,rfl⟩ := (I.vertex_lists _).mp hl
    exact (cyc v).transport I.name (fun c _ => I.move_name _ c)

end Layout.Index
end ConvexOrthogonal
