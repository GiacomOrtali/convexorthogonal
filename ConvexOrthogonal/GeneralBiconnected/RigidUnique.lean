import ConvexOrthogonal.GeneralBiconnected.RigidBands

/-! §5.3. Assemble the slot lists once per child, in key order.
The named positions belonging to different children are disjoint.
Changing to the skeleton vertex order preserves this fact. -/
namespace ConvexOrthogonal.Oracle.Bundle
open Position Seam
variable {J K E : Type} {B : Bundle J (Position J) K E}
  (n : J × Bank → Nat)

private def sideSlots (x : J × Bank) := Position.join x :: mark n x

private theorem side_nodup (x : J × Bank) : (sideSlots n x).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_range.map (fun _ _ h => (Position.tail.inj h).2)⟩
  intro m
  obtain ⟨_,_,e⟩ := List.mem_map.mp m
  cases e

private theorem side_exclusive {x y : J × Bank} (ne : x ≠ y)
    {p : Position J} (hx : p ∈ sideSlots n x) (hy : p ∈ sideSlots n y) : False := by
  simp only [sideSlots,mark,List.mem_cons,List.mem_map] at hx hy
  grind

private theorem side_home {x : J × Bank} {p : Position J} (hp : p ∈ sideSlots n x) :
    p.home = some x.1 ∧ ∀ j i, p ≠ Position.cell j i := by
  rcases List.mem_cons.mp hp with rfl | m
  · exact ⟨rfl,by simp⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,by simp⟩

private def group (B : Bundle J (Position J) K E) (j : J) :=
  sideSlots n (j,.right) ++ sideSlots n (j,.left) ++ (B.model j).rim

namespace Symbolic
variable (h : B.Symbolic)
include h

private theorem group_nodup (j : J) : (group n B j).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨side_nodup _ _,side_nodup _ _,?_⟩,
    (h.localNames j).unique,?_⟩
  · rintro p hp _ hy rfl
    exact side_exclusive _ (by simp) hp hy
  rintro p hp _ hy rfl
  obtain ⟨i,e⟩ := (h.localNames j).local_cell (.inl hy)
  rcases List.mem_append.mp hp with hr | hl
  · exact (side_home _ hr).2 j i e
  exact (side_home _ hl).2 j i e

private theorem group_home {j : J} {p : Position J} (hp : p ∈ group n B j) :
    p.home = some j := by
  rcases List.mem_append.mp hp with s | active
  · rcases List.mem_append.mp s with a | b
    · exact (side_home _ a).1
    exact (side_home _ b).1
  obtain ⟨_,rfl⟩ := (h.localNames j).local_cell (.inl active)
  rfl

private theorem groups (ks : List J) (nd : ks.Nodup) : (ks.flatMap (group n B)).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    rw [List.flatMap_cons]
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨h.group_nodup _ _,ih uniq,?_⟩
    rintro p hp _ ht rfl
    obtain ⟨i,m,e⟩ := List.mem_flatMap.mp ht
    have eq := Option.some.inj ((h.group_home _ hp).symm.trans (h.group_home _ e))
    exact absent (eq.symm ▸ m)

private theorem local_perm (j : J) :
    ((incidences [j]).flatMap (B.band n) ++ (B.model j).auxiliary.flatten).Perm
      (group n B j) := by
  classical
  apply List.perm_iff_count.mpr
  intro p
  simp [incidences,band,visible,h.enter,group,sideSlots,Component.rim,List.count_cons]
  ac_rfl

private theorem perm (js : List J) :
    ((incidences js).flatMap (B.band n) ++
      (js.flatMap (fun j => (B.model j).auxiliary)).flatten).Perm
        (js.flatMap (group n B)) := by
  induction js with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    have e : incidences (j :: js) = incidences [j] ++ incidences js := rfl
    rw [e,List.flatMap_append,List.flatMap_cons,List.flatten_append,List.flatMap_cons]
    refine List.Perm.trans ?_ ((h.local_perm n j).append ih)
    simpa only [List.append_assoc] using
      (((List.perm_append_comm (l₁:=(incidences js).flatMap (B.band n))
        (l₂:=(B.model j).auxiliary.flatten)).append_right
          (js.flatMap (fun i => (B.model i).auxiliary)).flatten).append_left
            ((incidences [j]).flatMap (B.band n)))

theorem unique {A : Layout (Position J) K E} (W : Wiring B A) (nd : B.keys.Nodup)
    {u v : PoleSpec (Dart E)} (q : State u v) :
    (B.run n W.vertices.flatten ++
      (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten ++
      (extra q .right ++ extra q .left)).Nodup := by
  have re := ((W.atVertices.flatMap_right (B.band n)).append_right _).trans (h.perm n B.keys)
  refine (re.symm.append_right _).nodup
    (List.nodup_append.mpr ⟨h.groups n _ nd,extra_unique q,?_⟩)
  rintro p hp _ hx rfl
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp hp
  have tag := h.group_home _ m
  rcases List.mem_append.mp hx with a | b
  · rw [extra_home _ _ a] at tag; contradiction
  rw [extra_home _ _ b] at tag
  contradiction

end Symbolic
end ConvexOrthogonal.Oracle.Bundle
