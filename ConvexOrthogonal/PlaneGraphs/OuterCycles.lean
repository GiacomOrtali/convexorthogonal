import ConvexOrthogonal.Preliminaries.Indexing
import ConvexOrthogonal.PlaneGraphs.OuterSymmetry

/-!
# §3.4, co:14. Recovering a cyclic order from a successor function

Two simple cycles of a deterministic successor that share an element have
the same entries in the same cyclic order. This applies to both rotations
at vertices and walks of alternating sector and edge incidences.
-/
namespace ConvexOrthogonal.Plane.Outer
variable {A B : Type} {σ : A → A} {τ : B → B} {u v : List A}

def Cycle (σ : A → A) (u : List A) : Prop := u.map σ = u.rotate 1

namespace Cycle

theorem transport (h : Cycle σ u) (p : A → B) (rel : ∀ a ∈ u, τ (p a) = p (σ a)) :
    Cycle τ (u.map p) := by
  unfold Cycle
  rw [← List.map_rotate, ← h, List.map_map, List.map_map]
  exact List.map_inj_left.mpr rel

private theorem reverse_rotate_one (l : List A) :
    (l.rotate 1).reverse.rotate 1 = l.reverse := by
  cases l <;> simp [List.rotate_cons_succ]

theorem transport_reverse (h : Cycle σ u) (p : A → B)
    (rel : ∀ a ∈ u, τ (p (σ a)) = p a) :
    Cycle τ (u.map p).reverse := by
  have eq : ((u.map p).map τ).rotate 1 = u.map p := by
    rw [← List.map_rotate, ← List.map_rotate, ← h, List.map_map, List.map_map]
    exact List.map_inj_left.mpr rel
  unfold Cycle
  rw [List.map_reverse, ← reverse_rotate_one ((u.map p).map τ),eq]

theorem rotated (h : Cycle σ u) (n : Nat) : Cycle σ (u.rotate n) := by
  unfold Cycle
  rw [List.map_rotate, h, List.rotate_rotate,List.rotate_rotate,Nat.add_comm]

private theorem heads (hu : Cycle σ u) (hv : Cycle σ v) (hh : u.head? = v.head?)
    (i : Nat) : (u.rotate i).head? = (v.rotate i).head? := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [← List.rotate_rotate, ← List.rotate_rotate, ← (hu.rotated i), ← (hv.rotated i),
      List.head?_map,List.head?_map,ih]

private theorem length_le (hu : Cycle σ u) (hv : Cycle σ v) (nu : u.Nodup)
    (nv : v ≠ []) (hh : u.head? = v.head?) : u.length ≤ v.length := by
  by_contra! h
  have e := heads hu hv hh v.length
  rw [List.rotate_length, ← hh, List.head?_rotate h] at e
  have h0 : 0 < u.length := by omega
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h,List.getElem?_eq_getElem h0,
    Option.some.injEq,nu.getElem_inj_iff] at e
  exact nv (List.length_eq_zero_iff.mp e)

private theorem eq_of_heads (hu : Cycle σ u) (hv : Cycle σ v)
    (nu : u.Nodup) (nv : v.Nodup) {a} (he : u.head? = some a) (hf : v.head? = some a) :
    u = v := by
  have hh := he.trans hf.symm
  have pu : u ≠ [] := by rintro rfl; contradiction
  have pv : v ≠ [] := by rintro rfl; contradiction
  apply List.ext_getElem (Nat.le_antisymm (length_le hu hv nu pv hh)
    (length_le hv hu nv pu hh.symm))
  intro i hi hj
  have ht := heads hu hv hh i
  rw [List.head?_rotate hi,List.head?_rotate hj,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] at ht
  exact Option.some.inj ht

theorem intersect (hu : Cycle σ u) (hv : Cycle σ v) (nu : u.Nodup) (nv : v.Nodup)
    {a} (ha : a ∈ u) (hb : a ∈ v) : u.IsRotated v := by
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem ha
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hb
  have h : u.rotate i = v.rotate j := by
    apply eq_of_heads (hu.rotated i) (hv.rotated j)
      (List.nodup_rotate.mpr nu) (List.nodup_rotate.mpr nv) (a := a)
    · rw [List.head?_rotate hi,List.getElem?_eq_getElem hi,ei]
    · rw [List.head?_rotate hj,List.getElem?_eq_getElem hj,ej]
  exact (List.IsRotated.forall u i).symm.trans (h.symm ▸ List.IsRotated.forall v j)

end Cycle

theorem split_rotation (h : u.IsRotated v) : ∃ a b, u = a ++ b ∧ v = b ++ a := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  exact ⟨_,_,(List.take_append_drop n u).symm,List.rotate_eq_drop_append_take hn⟩

variable {E : Type}

theorem items_nodup {l : List (Dart E)} (h : l.Nodup) : (items l).Nodup := by
  induction l with
  | nil => simp [items]
  | cons d l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    specialize ih nd
    simp [items] at ih
    simp [items,ih,out]

def itemStep (φ : Dart E → Dart E) : Item E → Item E
  | .inl d => .inr d
  | .inr d => .inl (φ d)

private theorem map_items {φ : Dart E → Dart E} {x a : Dart E}
    {l : List (Dart E)} (h : (x :: l).map φ = l ++ [a]) :
    (items (x :: l)).map (itemStep φ) = .inr x :: (items l ++ [.inl a]) := by
  induction l generalizing x with
  | nil =>
    have e := (List.cons.inj h).1
    simp [items,itemStep,e]
  | cons y l ih =>
    obtain ⟨e,he⟩ := List.cons.inj h
    specialize ih he
    change .inr x :: .inl (φ x) :: (items (y :: l)).map (itemStep φ) = _
    rw [e,ih]
    rfl

theorem cycle_items {φ : Dart E → Dart E} {l : List (Dart E)} (h : Cycle φ l) :
    Cycle (itemStep φ) (items l) := by
  cases l with
  | nil => rfl
  | cons x l =>
    have he : (x :: l).map φ = l ++ [x] := by simpa [Cycle] using h
    unfold Cycle
    rw [map_items he]
    change _ = (Sum.inl x :: Sum.inr x :: items l).rotate 1
    simp

end ConvexOrthogonal.Plane.Outer
