import ConvexOrthogonal.GeneralBiconnected.Inherits
import ConvexOrthogonal.GeneralBiconnected.RigidKinds

/-! §4 le:22. Occurrences in the walks of an expanded rigid
skeleton for arbitrary admissible boundary states. No dominance
domain or three-cap bound is assumed. -/
namespace ConvexOrthogonal
open Oracle
variable {E J : Type}

namespace Oracle
private theorem tail_subset {x y : Side E} (h : List.IsInfix x.darts y.darts) :
    x.rest ⊆ y.rest := by
  obtain ⟨m,n,he⟩ := h
  intro d hd
  cases m <;> simp only [List.nil_append, Side.darts, List.cons_append, List.cons.injEq] at he <;>
    simp [← he.2,hd]

theorem Occurs.measured {i : Item E} {s : Side E} {t : PathType} (h : Occurs i s t) :
    Admissible t (s.word i.2.shape) ∧ s.measured i.2.shape i.2.angle := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,l,hl,h⟩
  · exact ⟨i.2.left_ok.infix_of (Side.in_side h),
      fun d hd => i.2.left_measured _ (tail_subset h hd)⟩
  · exact ⟨i.2.right_ok.infix_of (Side.in_side h),
      fun d hd => i.2.right_measured _ (tail_subset h hd)⟩
  · obtain ⟨eq,_,ok⟩ := i.2.internal l hl
    have sub := Side.in_boundary (s:=i.2.shape) h
    exact ⟨⟨noPair_infix sub ((cyclicNoPair_iff _ _).mp ok).1,by simp⟩,
      fun d hd => eq _ (h.subset (List.mem_cons_of_mem _ hd))⟩

theorem Patch.on_walk (P : Patch J E) {x : J × Bank} {xs : List (J × Bank)} (h : x ∈ xs) :
    List.IsInfix (P.route x).darts (P.walk xs) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨P.walk l,P.walk r,by simp [walk,List.append_assoc]⟩
end Oracle

namespace SPQR.RStep
variable {N V : Type} {D : Data N E V} {d : Direction D.tree} [DecidableEq J]
    {R : RStep D d J} {X : Parts J E} (p : PartialShape (R.expand X).graph)

theorem occurs (hl : p.left = R.left X) (hr : p.right = R.right X) (x : J × Bank) :
    Occurs ⟨_,p⟩ ((R.patch X).route x) (kind (R.role p.kind x.1) x.2) := by
  have nd := R.planar.walks.symm.nodup (Wiring.nodup_banks _ R.order.nodup)
  have hm : x ∈ R.order.faces.flatten := by
    apply R.planar.walks.mem_iff.mpr
    exact List.mem_flatMap.mpr ⟨x.1,R.order.all _,by rcases x with ⟨_,_|_⟩ <;> simp⟩
  rw [ROrder.faces,List.flatten_cons,Seam.Routes.outer,List.nodup_append,
    List.nodup_append] at nd
  rw [ROrder.faces,List.flatten_cons,Seam.Routes.outer] at hm
  rw [role_kind]
  rcases List.mem_append.mp hm with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · have ne : x ∉ R.order.paths.l :: R.order.paths.ls := fun h => nd.1.2.2 x hx x h rfl
      refine .inr (.inl ⟨?_,?_⟩)
      · dsimp only
        cases p.kind <;> simp [ROrder.exterior,hx,ne] <;> rfl
      · change List.IsInfix _ p.right.darts
        rw [hr]
        exact (R.patch X).on_walk hx
    · have ne : x ∉ R.order.paths.r :: R.order.paths.rs := fun h => nd.1.2.2 x h x hx rfl
      refine .inl ⟨?_,?_⟩
      · dsimp only
        cases p.kind <;> simp [ROrder.exterior,hx,ne] <;> rfl
      · change List.IsInfix _ p.left.darts
        rw [hl]
        exact (R.patch X).on_walk hx
  · obtain ⟨xs,hs,h⟩ := List.mem_flatten.mp hx
    have off : x ∉ R.order.exterior p.kind :=
      fun z => nd.2.2 _ (R.outer_subset _ z) _ (List.mem_flatten.mpr ⟨_,hs,h⟩) rfl
    exact .inr (.inr ⟨ite_eq_right off,(R.patch X).walk xs,
      List.mem_append_left _ (List.mem_map_of_mem hs),(R.patch X).on_walk h⟩)

end SPQR.RStep
end ConvexOrthogonal
