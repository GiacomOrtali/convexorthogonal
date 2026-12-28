import ConvexOrthogonal.GeneralBiconnected.ROutputs

/-! §5.5. Discharge the numerical hypotheses on the catalogue using
only positions. At a pole use a different inside dart for each frozen
branch. Outside both poles charge its physical child identifier to C. -/
namespace ConvexOrthogonal
open Finset
variable {E J : Type} [DecidableEq E] [DecidableEq J]

theorem Plane.OnSide.of_positions {W : Plane E} {e : E} {xs : List J}
    {f : List (Dart E)} (hf : f ∈ W.faceSet) {x : Dart E} (hx : x ∈ f)
    (label : x.1 = e) (position : J → Dart E)
    (inside : ∀ j ∈ xs, position j ∈ f ∧ (position j).1 ≠ e)
    (distinct : ∀ j ∈ xs, ∀ k ∈ xs, position j = position k → j = k) : W.OnSide e xs := by
  refine ⟨f,hf,x,hx,label,?_⟩
  have sub : xs.toFinset.image position ⊆ f.toFinset := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact List.mem_toFinset.mpr (inside j (List.mem_toFinset.mp hj)).1
  have strict : xs.toFinset.image position ⊂ f.toFinset := by
    refine ⟨sub,?_⟩
    intro rev
    obtain ⟨j,hj,e'⟩ := mem_image.mp (rev (List.mem_toFinset.mpr hx))
    exact (inside j (List.mem_toFinset.mp hj)).2 ((congrArg Prod.fst e').trans label)
  have := card_lt_card strict
  rwa [card_image_of_injOn (fun i hi j hj =>
    distinct i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj))] at this

namespace SPQR.Mixed
variable {N V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v}

def Pattern.Frozen (p : Pattern J L d q) (C : Finset J) :=
  ∃ (U V X : List p.shape.keys) (a : p.shape.keys → Dart E)
    (b : p.shape.keys → Dart E) (c : p.shape.keys → J),
    p.shape.layout.keys.Nodup ∧ p.shape.layout.keys ⊆ U ++ V ++ X ∧
    (U.map a).Nodup ∧ U.map a ⊆ u.inside ∧
    (V.map b).Nodup ∧ V.map b ⊆ v.inside ∧
    (X.map c).Nodup ∧ ∀ j ∈ X.map c, j ∈ C

omit [DecidableEq E] [DecidableEq J] in
theorem Pattern.Frozen.nine {p : Pattern J L d q} {C : Finset J}
    (h : p.Frozen C) (small : C.card ≤ 3) : p.shape.layout.keys.length ≤ 9 := by
  obtain ⟨U,V,X,a,b,c,nd,cover,da,ia,db,ib,dc,ic⟩ := h
  have ua := da.length_le_of_subset ia
  have vb := db.length_le_of_subset ib
  have cx := dc.length_le_of_subset (show X.map c ⊆ C.toList from
    fun _ hj => Finset.mem_toList.mpr (ic _ hj))
  have sub := nd.length_le_of_subset cover
  simp only [List.length_map,Finset.length_toList,List.length_append] at ua vb cx sub
  have pole (r : PoleSpec (Dart E)) (a : PortRecord r) : r.inside.length ≤ 3 := by
    have le := a.degree_le_four
    rw [PortRecord.order,List.length_append,a.block_perm.length_eq,a.rest_perm.length_eq] at le
    have := List.length_pos_iff.mpr r.outside_ne
    omega
  have := pole u q.portU
  have := pole v q.portV
  omega

end SPQR.Mixed
end ConvexOrthogonal
