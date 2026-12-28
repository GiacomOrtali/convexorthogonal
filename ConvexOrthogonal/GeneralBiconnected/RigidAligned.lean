import ConvexOrthogonal.GeneralBiconnected.RigidRows

/-! §5.3. The row alignment checks on the two paths and the faces
follow directly from the tagged banks. The rows added for the
lenses and for inactive padding contain no frozen word. -/
namespace ConvexOrthogonal.Oracle
variable {J S K E : Type} {A : Layout S K E} {B : Bundle J S K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {q : State u v}

private theorem slot_key (m : Component S K E) (b : Bank) (k : K) (c : Bank)
    (e : Sum.inr (k,c) ∈ m.material.slots b) :
    kind ((A.child k).role) c = kind (m.role A) b := by
  cases m with
  | frozen i =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (List.mem_singleton.mp e))
    rfl
  | chain | lens => cases b <;> simp [Component.material,Material.slots] at e

theorem Sites.nonempty (P : Sites J S K) (x : J × Bank) (xs : List (J × Bank)) :
    P.path x xs ≠ [] := by
  suffices P.block x ≠ [] from fun h => this (List.append_eq_nil_iff.mp h).1
  unfold block
  cases P.child x.1 with
  | frozen => exact List.cons_ne_nil _ _
  | chain c =>
    have ne : c.pairs ≠ [] := fun h => by have := c.six; rw [h] at this; contradiction
    cases x.2 <;> simp [Material.slots,ChainCells.left,ChainCells.right,ne]
  | lens => cases x.2 <;> simp [Material.slots,LensCells.left,LensCells.right]

namespace Wiring

private theorem type_cycle {xs : List (J × Bank)} {t : PathType}
    (types : ∀ x ∈ xs, kind ((B.model x.1).role A) x.2 = t)
    (k : K) (b : Bank) (m : Sum.inr (k,b) ∈ B.sites.cycle xs) :
    kind (roles A.child k) b = t := by
  obtain ⟨x,e,h⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp h with h | h
  · contradiction
  exact (slot_key (A:=A) (B.model x.1) x.2 _ _ h).trans (types _ e)

private theorem type_path {x : J × Bank} {xs : List (J × Bank)} {t : PathType}
    (types : ∀ y ∈ x :: xs, kind ((B.model y.1).role A) y.2 = t)
    (k : K) (b : Bank) (m : Sum.inr (k,b) ∈ B.sites.path x xs) :
    kind (roles A.child k) b = t := by
  rcases List.mem_append.mp m with h | h
  · exact (slot_key (A:=A) (B.model x.1) x.2 _ _ h).trans (types _ List.mem_cons_self)
  exact type_cycle (B:=B) (fun y e => types y (List.mem_cons_of_mem _ e)) _ _ h

theorem Tagged.typed (tags : W.Tagged q) (faces : W.CoversFaces)
    (flat : ∀ l ∈ A.inactive, ∀ k b, Sum.inr (k,b) ∉ l) :
    ∀ a ∈ A.rows q, Aligned (roles A.child) a := by
  intro a m k b h
  rcases List.mem_cons.mp m with rfl | m
  · change Sum.inr (k,b) ∈ A.left at h
    rw [← W.left] at h
    exact type_path tags.left _ _ h
  rcases List.mem_cons.mp m with rfl | m
  · change Sum.inr (k,b) ∈ A.right at h
    rw [← W.right] at h
    exact type_path tags.right _ _ h
  rcases List.mem_append.mp m with m | m
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp (faces.mem_iff.mp hl) with m | m
    · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp m
      exact type_cycle (tags.inner _ hx) _ _ h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp m
    generalize B.model j = z at hj
    cases z with
    | frozen | chain => exact (List.not_mem_nil hj).elim
    | lens =>
      obtain rfl := List.mem_singleton.mp hj
      simp at h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp m
  exact (flat _ hl k b h).elim

end Wiring
end ConvexOrthogonal.Oracle
