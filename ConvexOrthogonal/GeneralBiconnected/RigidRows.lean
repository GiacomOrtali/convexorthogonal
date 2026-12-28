import ConvexOrthogonal.GeneralBiconnected.RigidReady

/-! §5.3. Face tags and the skeleton walks determine the role of
each bank. In particular every chain lies on two rows of the required
types, and a lens with an exterior bank must be among the non-chain
candidates that were left unlocked. -/
namespace ConvexOrthogonal.Oracle
open Seam PartialShape
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {q : State u v}

private theorem infix_cycle (s : Sites J D K) {x : J × Bank} {xs : List (J × Bank)}
    (m : x ∈ xs) : List.IsInfix (s.block x) (s.cycle xs) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  refine ⟨s.cycle l ++ [Sum.inl (s.before x)],s.cycle r,?_⟩
  simp [Sites.cycle,Sites.entry,List.append_assoc]

private theorem infix_path (s : Sites J D K) {x y : J × Bank} {xs : List (J × Bank)}
    (m : x ∈ y :: xs) : List.IsInfix (s.block x) (s.path y xs) := by
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨[],_,rfl⟩
  obtain ⟨l,r,e⟩ := infix_cycle s m
  exact ⟨s.block y ++ l,r,by rw [Sites.path,← e]; simp [List.append_assoc]⟩

namespace Wiring

theorem walks (W : Wiring B A) {j : J} (mem : j ∈ B.keys) (b : Bank) :
    (j,b) ∈ (W.paths.outer :: W.inner).flatten :=
  W.onWalks.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,mem,by cases b <;> simp⟩)

theorem Tagged.row (tags : W.Tagged q) {j : J} (mem : j ∈ B.keys) (b : Bank)
    {ds : List D} (eq : B.sites.block (j,b) = ds.map Sum.inl) :
    ChainCells.OnRow A q ds (kind ((B.model j).role A) b) := by
  have m := W.walks mem b
  rw [List.flatten_cons,Routes.outer] at m
  rcases List.mem_append.mp m with h | h
  · rcases List.mem_append.mp h with r | l
    · exact .inr (.inl ⟨tags.right _ r,by rw [← W.right,← eq]; exact infix_path _ r⟩)
    exact .inl ⟨tags.left _ l,by rw [← W.left,← eq]; exact infix_path _ l⟩
  obtain ⟨xs,hit,h⟩ := List.mem_flatten.mp h
  refine .inr (.inr ⟨tags.inner _ hit _ h,_,W.faces _ hit,[],_,rfl,?_⟩)
  rw [List.append_nil,← eq]
  exact infix_cycle _ h

theorem Tagged.chain (tags : W.Tagged q) {j : J} (mem : j ∈ B.keys)
    {x : ChainData D E} (e : B.model j = .chain x) :
    ChainCells.OnRow A q x.cells.left x.role.left ∧
    ChainCells.OnRow A q x.cells.right x.role.right := by
  have left := tags.row mem .left (ds:=x.cells.left) (by
    simp [Sites.block,Bundle.sites,e,Component.material,Material.slots])
  have right := tags.row mem .right (ds:=x.cells.right) (by
    simp [Sites.block,Bundle.sites,e,Component.material,Material.slots])
  rw [e] at left right
  exact ⟨left,right⟩

theorem Tagged.outside (tags : W.Tagged q) {j : J} (mem : j ∈ B.keys)
    (mixed : (B.model j).role A ≠ .II) :
    ∃ b, (j,b) ∈ (match q.kind with
      | .II => []
      | .OI => W.paths.l :: W.paths.ls
      | .IO => W.paths.r :: W.paths.rs) := by
  have hit : ∃ b, kind ((B.model j).role A) b = .O := by
    cases e : (B.model j).role A with
    | II => exact (mixed e).elim
    | IO => exact ⟨.right,rfl⟩
    | OI => exact ⟨.left,rfl⟩
  obtain ⟨b,out⟩ := hit
  refine ⟨b,?_⟩
  have m := W.walks mem b
  rw [List.flatten_cons,Routes.outer] at m
  rcases List.mem_append.mp m with h | h
  · rcases List.mem_append.mp h with r | l
    · have eq := (tags.right _ r).symm.trans out
      cases e : q.kind <;> simp [e,PairType.right] at eq
      exact r
    have eq := (tags.left _ l).symm.trans out
    cases e : q.kind <;> simp [e,PairType.left] at eq
    exact l
  obtain ⟨xs,hit,h⟩ := List.mem_flatten.mp h
  exact (by have := (tags.inner _ hit _ h).symm.trans out; contradiction)

end Wiring
end ConvexOrthogonal.Oracle

