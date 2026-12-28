import ConvexOrthogonal.GeneralBiconnected.ContextOpenAtom
import ConvexOrthogonal.GeneralBiconnected.ContextOpenPieces
import ConvexOrthogonal.GeneralBiconnected.ContextPieces

/-! §4.1 le:21(b). Keep one marked disk and split its complement
into one Q-piece per remaining edge of the ambient open disk. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open Plane SPQR

theorem assemble {E : Type} [DecidableEq E] {p i : Item E}
    (reg : p.1.RegularBoundary p.2.left p.2.right) (order : p.1.FollowsRotation)
    (A : Disk p.1 i) (sub : Inherits p i) :
    ∃ (J : Type) (S : Seam J E) (k : J), S.item k = i ∧ Nonempty (Pieces p S) := by
  let R := {e : E // e ∈ p.1.edges ∧ e ∉ i.1.edges}
  let J := Option R
  let rest : List R := (p.1.edges.filter (fun e => decide (e ∉ i.1.edges))).attachWith _
    (fun _ m => ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩)
  have one (e : R) := open_atom p reg order (e.1,false) e.2.1
  choose z hz using one
  let piece : J → Item E
    | none => i
    | some e => ⟨_,z e⟩
  let S : Seam J E := {
    keys := none :: rest.map some
    item := piece
    owner := fun e => if h : e ∈ p.1.edges ∧ e ∉ i.1.edges then some ⟨e,h⟩ else none
    join := fun x => p.2.shape.sector (match x.2 with
      | .left => (piece x.1).2.left.start
      | .right => (piece x.1).2.right.start)
    home := by
      intro k e m
      cases k with
      | none => exact dite_eq_right (fun h => h.2 m)
      | some a =>
        obtain rfl : e = a.1 := List.mem_singleton.mp m
        exact dite_eq_left a.2 }
  let arm : ∀ j : J, Parallel.Branch (S.item j).1
    | none => A.cut
    | some e => Drawing.atomBranch (e.1,false)
  have all (j : J) : j ∈ S.keys := by
    cases j with
    | none => exact List.mem_cons_self
    | some e =>
      apply List.mem_cons_of_mem
      apply List.mem_map_of_mem
      unfold rest
      rw [List.mem_attachWith,List.mem_filter]
      exact ⟨e.2.1,decide_eq_true e.2.2⟩
  have nd : S.keys.Nodup := by
    have eq : rest.map Subtype.val = p.1.edges.filter (fun e => decide (e ∉ i.1.edges)) :=
      List.attachWith_map_subtype_val _
    have n : rest.Nodup := List.Nodup.of_map _ (eq.symm ▸ p.2.partition.unique.filter _)
    exact List.nodup_cons.mpr ⟨by simp,n.map (fun _ _ h => Option.some.inj h)⟩
  have copied (j : J) : Inherits p (S.item j) := by
    cases j with
    | none => exact sub
    | some e => exact (hz e).2.2
  refine ⟨J,S,none,rfl,⟨⟨arm,?_,?_,all,nd,?_,?_,copied⟩⟩⟩
  · rintro (_|e)
    · exact A.left
    exact (hz e).1.symm
  · rintro (_|e)
    · exact A.right
    exact (hz e).2.1.symm
  · have unique : S.edges.Nodup := by
      unfold Seam.edges
      suffices ∀ js : List J, js.Nodup → (js.flatMap (fun j => (S.item j).1.edges)).Nodup
        from this _ nd
      intro js h
      induction js with
      | nil => exact List.nodup_nil
      | cons j js ih =>
        obtain ⟨out,n⟩ := List.nodup_cons.mp h
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨(S.item j).2.partition.unique,ih n,?_⟩
        intro e he _ m rfl
        obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp m
        exact out (((S.home k _ h).symm.trans (S.home j _ he)) ▸ hk)
    apply (List.perm_ext_iff_of_nodup unique p.2.partition.unique).mpr
    intro e
    constructor
    · intro h
      obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
      exact (copied j).edges m
    intro he
    by_cases h : e ∈ i.1.edges
    · exact List.mem_flatMap.mpr ⟨none,all _,h⟩
    exact List.mem_flatMap.mpr ⟨some ⟨e,he,h⟩,all _,List.mem_cons_self⟩
  rintro (_|e)
  · exact A.order
  exact Q.follows _

end ConvexOrthogonal.Oracle.Seam.OpenDisk
