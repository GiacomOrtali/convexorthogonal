import ConvexOrthogonal.GeneralBiconnected.RigidPlacement

/-! §5.3. An inclusion of marked non-chain systems up to a change
of cuts suffices even when the incidence graph in a lens descriptor
is stored in a different vertex order. -/
namespace ConvexOrthogonal
open PartialShape Lens

private theorem matching_vertices {X : Type} {rows order target : List (List X)}
    (p : List.Forall₂ List.Perm order target)
    (distinct : order.flatten.Nodup) (size : rows.length = order.length)
    (matching : ∀ l ∈ order, ∃ t ∈ rows, t.Perm l)
    (nonempty : ∀ l ∈ rows, l ≠ []) :
    ∃ ys, rows.Perm ys ∧ List.Forall₂ List.Perm ys target := by
  induction p generalizing rows with
  | nil =>
    have : rows = [] := List.length_eq_zero_iff.mp size
    subst rows
    exact ⟨_,.nil,.nil⟩
  | @cons a b xs ys h _ ih =>
    obtain ⟨t,mt,pt⟩ := matching a List.mem_cons_self
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (nonempty _ mt)
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mt
    have split : (l ++ t :: r).Perm (t :: (l ++ r)) := List.perm_middle
    rw [List.flatten_cons,List.nodup_append] at distinct
    rw [split.length_eq,List.length_cons,List.length_cons] at size
    have next : ∀ u ∈ xs, ∃ v ∈ l ++ r, v.Perm u := by
      intro u m
      obtain ⟨v,mv,pv⟩ := matching u (List.mem_cons_of_mem _ m)
      rcases List.mem_cons.mp (split.mem_iff.mp mv) with eq | inside
      · subst v
        exact (distinct.2.2 _ (pt.mem_iff.mp he) _
          (List.mem_flatten.mpr ⟨_,m,pv.mem_iff.mp he⟩) rfl).elim
      exact ⟨v,inside,pv⟩
    obtain ⟨us,mp,ok⟩ := ih distinct.2.1 (Nat.succ.inj size) next
      (fun x mx => nonempty x (split.mem_iff.mpr (List.mem_cons_of_mem _ mx)))
    exact ⟨t :: us,split.trans (.cons _ mp),.cons (pt.trans h) ok⟩

theorem SameCut.fixed {E : Type} {B G K : Plane E} (s : SameCut G K)
    (nonempty : ∀ l ∈ G.vertices, l ≠ []) (f : Embedding.Fixed B K) :
    Embedding.Fixed B G := by
  obtain ⟨edges,order,p,h⟩ := f
  have nd := s.target.vertices.symm.nodup (Plane.darts_nodup _ s.target.unique)
  refine ⟨s.edges.trans edges,matching_vertices h (p.flatten.nodup nd)
    (s.vertices.length.trans p.length_eq) ?_ nonempty⟩
  intro l m
  obtain ⟨t,mt,r⟩ := s.vertices.toLeft l (p.mem_iff.mpr m)
  exact ⟨t,mt,r.perm⟩

namespace SPQR.RStep.Selected
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {Y : Parts J E}
  {H B : Plane E} {A : Wire D → Frame E → Prop} [DecidableEq J]

theorem lens (sel : R.Selected Y F) (ih : ∀ j, Situated H L F A (R.wire j))
    (input : H.Input) (j : J) (cover : Region.Includes (Embedding.systems B)
      (F (R.wire j)) (L (R.wire j)).1 (L (R.wire j)).2) :
    Embedding.systems B (Y.item j).1 (Y.item j).2.left (Y.item j).2.right := by
  obtain ⟨G,cut,m⟩ := sel.origin j
  have data := ih j
  obtain ⟨a,b⟩ := data.marked _ _ _ m
  obtain ⟨K,s,eq,_,_,nc,_⟩ := cover _ _ _ m
    ⟨data.parts _ _ _ m,data.euler _ _ _ m,data.outer _ _ _ m,a,b,by
      intro f hf e
      have := data.lengths _ _ _ m f hf
      rw [e] at this
      contradiction⟩
  have n := (same_nonChain cut).mpr ((same_nonChain s).mpr nc)
  have raw := sel.raw j (.inr n)
  obtain ⟨reg,follow,conn⟩ := sel.geometry ih j
  exact ⟨(cut.trans s).fixed (data.nonempty input raw) eq,follow,conn,n,reg⟩

end SPQR.RStep.Selected
end ConvexOrthogonal

