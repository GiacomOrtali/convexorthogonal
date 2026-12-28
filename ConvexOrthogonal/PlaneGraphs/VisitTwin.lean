import ConvexOrthogonal.PlaneGraphs.IndexRotation

/-!
# Recovering twin darts after subdivision (§3.2)

The face successor followed by the inverse vertex rotation sends
the list of darts visiting a subdivided edge to the reverse of the
opposite list. This includes the two ends of the old edge.
-/
namespace ConvexOrthogonal.Plane
open Outer
variable {E : Type} {G : Plane E}

private theorem cycle_block {C : Type} {σ : C → C} {x y : C} {l t : List C}
    (h : Cycle σ ((x :: l) ++ t)) (next : (t ++ [x]).head? = some y) :
    (x :: l).map σ = l ++ [y] := by
  have eq : ((x :: l) ++ t).map σ = (l ++ t) ++ [x] := by simpa [Cycle] using h
  obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp next
  rw [List.map_append, List.append_assoc, hw] at eq
  have e : (x :: l).map σ ++ t.map σ = (l ++ [y]) ++ w := by simpa using eq
  exact List.append_inj_left e (by simp)

variable [DecidableEq E] (I : G.subdivision.Indices)
variable (part : G.Partitions) (hf : G.FollowsRotation)

include part hf in
private theorem visit_next (d : Dart E) (hd : d.1 ∈ G.edges) :
    (G.visit d).map (I.move I.next) = (G.visit d).tail ++ [.inl (rotation G d.twin)] := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp (part.walks.mem_iff.mpr ((mem_darts d _).mpr hd))
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  have hc := (face_cycle part hf hl).rotated a.length
  rw [List.rotate_append_length_eq] at hc
  change Cycle _ (d :: (b ++ a)) at hc
  have eq : (d :: (b ++ a)).map (rotation G ∘ Dart.twin) = (b ++ a) ++ [d] := by
    simpa [Cycle] using hc
  have hh : ((b ++ a) ++ [d]).head? = some (rotation G d.twin) := by rw [← eq]; rfl
  have sub : Cycle (I.move I.next) ((a ++ d :: b).flatMap G.visit) := by
    obtain ⟨t,ht⟩ : ∃ t, (t,a ++ d :: b) ∈ G.faces := by
      rcases List.mem_cons.mp hl with h | h
      · exact ⟨.O,by simp [faces,h]⟩
      · exact ⟨.I,by simp [faces,h]⟩
    apply I.named_face (q := G.expandFace (t,a ++ d :: b))
    rw [subdivision_faces]
    exact List.mem_map.mpr ⟨_,ht,rfl⟩
  rw [List.flatMap_append] at sub
  have hr := sub.rotated (a.flatMap G.visit).length
  rw [List.rotate_append_length_eq, List.flatMap_cons, List.append_assoc, ← List.flatMap_append] at hr
  apply cycle_block (x := .inl d) (t := (b ++ a).flatMap G.visit) hr
  generalize b ++ a = l at hh ⊢
  cases l with
  | nil =>
    change some d = _ at hh
    rw [← Option.some.inj hh]
    rfl
  | cons z zs =>
    change some z = _ at hh
    rw [← Option.some.inj hh]
    rfl

variable {σ : Equiv.Perm G.subdivision.CornerIx}
variable (hv : ∀ l ∈ G.subdivision.vertices, Cycle (I.move σ) l)

include hv part in
private theorem visit_rotate (d : Dart E) (hd : d.1 ∈ G.edges) :
    (G.visit d.twin).reverse.map (I.move σ) =
      (G.visit d).tail ++ [.inl (rotation G d.twin)] := by
  obtain ⟨v,hv',hm⟩ := List.mem_flatten.mp
    (part.vertices.mem_iff.mpr ((mem_darts d.twin _).mpr hd))
  have first : I.move σ (.inl d.twin) = .inl (rotation G d.twin) :=
    (vertex_cycle part hv').conjugate (p := Sum.inl) (hv _ (mem_real hv')) (.refl _) hm
  have step (i : ℕ) (hi : i ∈ G.positions d.1) :
      I.move σ (.inr (d.1,i,!d.2)) = .inr (d.1,i,d.2) := by
    have hc := hv _ (mem_virtual hd hi)
    simp [Cycle] at hc
    cases h : d.2 <;> simp [hc]
  let l := if d.2 then (G.positions d.1).reverse else G.positions d.1
  have rev : (G.visit d.twin).reverse =
      l.map (fun i => Sum.inr (d.1,i,!d.2)) ++ [.inl d.twin] := by
    cases h : d.2 <;> simp [visit,Dart.twin,h,l]
  rw [rev,List.map_append,List.map_singleton,first,List.map_map]
  congr 1
  change l.map _ = l.map _
  apply List.map_congr_left
  intro i hi
  apply step
  unfold l at hi
  split at hi
  · exact List.mem_reverse.mp hi
  · exact hi

include part hf hv in
theorem visit_twin (d : Dart E) (hd : d.1 ∈ G.edges) :
    (G.visit d).map (I.move σ.symm ∘ I.move I.next) = (G.visit d.twin).reverse := by
  rw [← List.map_map, visit_next I part hf d hd, ← visit_rotate I part hv d hd, List.map_map]
  simp [Function.comp_def, I.move_undo]

end ConvexOrthogonal.Plane
